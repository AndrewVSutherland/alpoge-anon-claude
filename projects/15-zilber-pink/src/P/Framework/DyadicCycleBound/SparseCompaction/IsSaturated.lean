module

public import P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective
public import P.Framework.DyadicCycleBound.SumProductFormulas.NormFlags

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2
structure IntermediateFieldBaseSubmoduleSum (l : ℕ) where
  intermediateFieldInProof_6 : Type
  NumberFieldFinrankCondition_4 : intermediateFieldInProof_6 → Type
  [i1Impl : Fintype intermediateFieldInProof_6] [i2Impl : ∀ k, Fintype (NumberFieldFinrankCondition_4 k)]
  base : ∀ k, (NumberFieldFinrankCondition_4 k → submoduleInProof_6 l) → submoduleInProof_3
attribute [instance] IntermediateFieldBaseSubmoduleSum.i1Impl IntermediateFieldBaseSubmoduleSum.i2Impl
def IntermediateFieldBaseSubmoduleSum.IsShiftedBaseInstance {l} (𝓜 : IntermediateFieldBaseSubmoduleSum l) (Λ : Type) (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) : Prop :=
  ∃ (k : 𝓜.intermediateFieldInProof_6) (arg : 𝓜.NumberFieldFinrankCondition_4 k → Option Λ) (sh : 𝓜.NumberFieldFinrankCondition_4 k → zMod l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def DecCardCondition {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ submoduleInProof_4 S μ
def IsSaturatedImpl {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace LevelReduction
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def idealMvPowerSeries (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ submoduleInProof_4 S μ
lemma idealMvPowerSeries.mono (h : idealMvPowerSeries M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : idealMvPowerSeries M' S' ν :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, dec, a.trans h1, b, submoduleInProof_27 c h2⟩
lemma idealMvPowerSeries.map (h : idealMvPowerSeries M S ν) (g : N → α) : idealMvPowerSeries M S fun ω => g (ν ω) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, g ∘ dec, a, fun ω => congrArg g (b ω), c⟩
lemma idealMvPowerSeries.comp (h : idealMvPowerSeries M S ν) (r : R → R') : idealMvPowerSeries M S fun ω => ν fun i => ω (r i) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h
  ⟨I, i, fun ω => μ fun j => ω (r j), dec, a, fun _ => b _, submoduleGt_5 c (Sum.map r id)⟩
lemma idealMvPowerSeries.const (n : N) : idealMvPowerSeries 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => nofun, fun _ => n, by simp, fun _ => rfl,
    submoduleInProof_40 oneGt fun _ => oneIdentity_2 (funext nofun)⟩
lemma idealMvPowerSeries.productSubmodules [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, idealMvPowerSeries M S (ν i)) :
    idealMvPowerSeries (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  unfold idealMvPowerSeries at h; choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun b i => dec i fun a => b ⟨i, a⟩,
    ?_, fun ω => funext fun i => h2 i ω, ?_⟩
  · rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
    exact (prod_le_pow_card _ _ _ fun i _ => h1 i).trans_eq (by simp)
  · refine submoduleInProof_40 (submoduleGt fun i => submoduleGt_5 (h3 i) (Sum.map id (Sigma.mk i))) fun x => propextExactsEq ?_
    simp [funext_iff, Sigma.forall]
lemma idealMvPowerSeries.evalEqZero {ν' : (R → F) → α} (h : idealMvPowerSeries M S ν) (h' : idealMvPowerSeries M' S' ν') :
    idealMvPowerSeries (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  obtain ⟨I', _, μ', bIdentity, h1Impl, h2', h3Impl⟩ := h'
  refine ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω),
    fun b => (dec (b ∘ Sum.inl), bIdentity (b ∘ Sum.inr)), ?_, fun ω => Prod.ext (h2 ω) (h2' ω), ?_⟩
  · rw [Fintype.card_sum, pow_add]; exact Nat.mul_le_mul h1 h1Impl
  · exact submoduleInProof_40 (submoduleGt_3 (submoduleGt_5 h3 (Sum.map id Sum.inl)) (submoduleGt_5 h3Impl (Sum.map id Sum.inr)))
      fun x =>
      propextExactsEq (by simp [funext_iff, Sum.forall])
lemma idealMvPowerSeries.mprInProof [Fintype ι] (h : idealMvPowerSeries M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    idealMvPowerSeries (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, dec, hI, hν, hμ⟩ := h
  refine ⟨Fin (w + 1), inferInstance, _, normedFieldEqNorm, by simp, fun ω => (kIdentity (hw _ _)).symm, ?_⟩
  have hg : submoduleInProof_4 S fun x : R ⊕ Fin (w + 1) → F => μ fun i => x (Sum.inl i) :=
    submoduleGt_5 hμ (Sum.map Sum.inl id)
  have hvImpl (x : (R ⊕ Fin (w + 1)) ⊕ I → F) j :
      f j (dec fun i => x (Sum.inr i)) ((r j).elim 0 fun i => x (Sum.inl (Sum.inl i))) <
        2 ^ (w + 1) :=
    (single_le_sum (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw _ fun _ => _)
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleInProof_4.use hg <| submoduleGt_13 (G := ι) hvImpl
    (p := fun x V => normedFieldEqNorm (fun k => x (Sum.inl (Sum.inr k))) = ∑ j, V j)
    (submoduleGt fun j => submoduleCard_3 (K := Option (I ⊕ Fin (w + 1)))
      (g := fun y k => k.elim ((r j).elim 0 fun i => y (Sum.inl (Sum.inl (Sum.inl i))))
        (Sum.elim (fun i => y (Sum.inl (Sum.inr i))) fun k => y (Sum.inr (j, k))))
      (by rintro (_ | _ | _) <;> (try cases r j) <;> first | exact CompCondition.existsArithmeticAbelianHeights _ | exact CompCondition.const 0)
      fun z => adjoinEqTop (normedFieldEqNorm (fun k => z (some (Sum.inr k))) =
        f j (dec fun i => z (some (Sum.inl i))) (z none)))
    (submoduleGtSum (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _)) ?_) fun x => ?_
  · have h1 := Nat.lt_two_pow_self (n := card I)
    have h2 := Nat.lt_two_pow_self (n := w + 1)
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_add]
    generalize 2 ^ card I = a at *; generalize 2 ^ (w + 1) = t at *; generalize card ι = n
    have := Nat.le_mul_of_pos_left t (show 0 < M by omega)
    nlinarith [Nat.mul_le_mul_left n (Nat.mul_le_mul_right t hI), Nat.mul_le_mul_left n this,
      Nat.mul_le_mul_left n h2, Nat.le_mul_of_pos_right M (show 0 < t by omega)]
  · simp only [hν]
    exact propextExactsEq ⟨fun e => (congrArg normedFieldEqNorm e).trans (kIdentity (hw _ _)), aIdentity_2⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : RealDepData (Fin z) z}
lemma powBoundLe (h : c ≤ c') : Γ.logHeightLeFinrank_2 c ≤ Γ.logHeightLeFinrank_2 c' := rangePolynomialIdentityLe h
lemma monomialLeK (n) : n * Γ.logHeightLeFinrank_2 c ≤ Γ.logHeightLeFinrank_2 (n + c) := mulLeAdd_9 n
lemma addBound_80 {a b} (h : a ≤ Γ.logHeightLeFinrank_2 c) (h' : b ≤ Γ.logHeightLeFinrank_2 c') : a + b ≤ Γ.logHeightLeFinrank_2 (2 + (c + c')) := addBound_14 h h'
lemma powBoundInProof_79 : z ^ c ≤ Γ.logHeightLeFinrank_2 c := powBoundInProof_65
def MonoCondition (Γ : RealDepData (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := idealMvPowerSeries (z ^ (c + 2)) (Γ.logHeightLeFinrank_2 c) ν
def subringAlgebraicNumbers (Γ : RealDepData (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := idealMvPowerSeries (Γ.logHeightLeFinrank_2 c) (Γ.logHeightLeFinrank_2 c) ν
lemma MonoCondition.mono (h : MonoCondition Γ c ν) (hc : c ≤ c') : MonoCondition Γ c' ν := idealMvPowerSeries.mono h (powBoundInProof_46 (by omega)) (powBoundLe hc)
lemma subringAlgebraicNumbers.mono (h : subringAlgebraicNumbers Γ c ν) (hc : c ≤ c') : subringAlgebraicNumbers Γ c' ν := idealMvPowerSeries.mono h (powBoundLe hc) (powBoundLe hc)
lemma MonoCondition.optionEquivLeftEqPolynomial (h : MonoCondition Γ c ν) : subringAlgebraicNumbers Γ (c + 2) ν := idealMvPowerSeries.mono h powBoundInProof_79 (powBoundLe (by omega))
lemma subringAlgebraicNumbers.up (h : subringAlgebraicNumbers Γ c ν) : subringAlgebraicNumbers (Γ.up c) 0 ν :=
  idealMvPowerSeries.mono h (by simp [RealDepData.up, RealDepData.logHeightLeFinrank_2]) (by simp [RealDepData.up, RealDepData.logHeightLeFinrank_2])
lemma MonoCondition.map (h : MonoCondition Γ c ν) (g : N → α) : MonoCondition Γ c fun ω => g (ν ω) := idealMvPowerSeries.map h g
lemma MonoCondition.congr (h : MonoCondition Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : MonoCondition Γ c ν' := by
  rwa [show ν' = ν from funext e]
lemma MonoCondition.comp (h : MonoCondition Γ c ν) (r : R → R') : MonoCondition Γ c fun ω => ν fun i => ω (r i) := idealMvPowerSeries.comp h r
lemma MonoCondition.const (n : N) : MonoCondition Γ c fun _ : R → F => n :=
  (idealMvPowerSeries.const n).mono (Nat.one_le_pow _ _ (by have := hz.out; omega)) (Nat.zero_le _)
lemma MonoCondition.productSubmodules [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, MonoCondition Γ c (ν i)) :
    MonoCondition Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (idealMvPowerSeries.productSubmodules h).mono (by rw [← pow_mul]; exact powBoundInProof_46 (by nlinarith)) ((monomialLeK _).trans (powBoundLe (by nlinarith)))
lemma MonoCondition.evalEqZero {ν' : (R → F) → α} (h : MonoCondition Γ c ν) (h' : MonoCondition Γ c' ν') :
    MonoCondition Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (idealMvPowerSeries.evalEqZero h h').mono (by rw [← pow_add]; exact powBoundInProof_46 (by omega)) (addBound_80 le_rfl le_rfl)
lemma MonoCondition.sum' [Fintype ι] (h : MonoCondition Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ)
    (hι : subringInProof_5 z c' ι) {m : ℕ} (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m)
    (h0 : 0 < m) :
    idealMvPowerSeries (2 * m) (Γ.logHeightLeFinrank_2 (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have h2 : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by
    have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  exact (idealMvPowerSeries.mprInProof h r f (Nat.log 2 m) fun n b =>
    (hw n b).trans_lt (Nat.lt_pow_succ_log_self one_lt_two m)).mono h2 <|
    (addBound_80 le_rfl ((castMatrix_2 (castMatrix_2 (castMatrix_2 (aLePow_3 400) (addLePow_4 hι (pow_zero z).ge)) le_rfl)
    (h2.trans (castMatrix_2 (aLePow_3 2) hm))).trans powBoundInProof_79)).trans (powBoundLe (by omega))
lemma MonoCondition.logLeFinrank [Fintype ι] (h : MonoCondition Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : subringInProof_5 z c' ι) :
    MonoCondition Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} :=
  MonoCondition.congr ((h.sum' (fun j => some (r j)) (fun j n b => if p j n b then 1 else 0) hι le_rfl
    (fun n b => by simpa using (card_filter_le _ _).trans hι) (by have := hz.out; positivity)).mono
    ((castMatrix_2 (aLePow_3 2) le_rfl).trans (powBoundInProof_46 (by omega))) le_rfl) fun _ => card_filter _ _
lemma MonoCondition.subInProof_8 (r : R) : MonoCondition Γ 412 fun ω => ω r := by
  refine MonoCondition.congr ((((MonoCondition.const (c := 0) ()).logLeFinrank (c' := 0) (fun _ : Unit => r)
    (fun _ _ t => t = 1) (by simp [subringInProof_5])).map fun k : ℕ => (k : F)).mono (by omega)) fun ω => ?_
  rcases (by decide : ∀ t : F, t = 0 ∨ t = 1) (ω r) with e | e <;> simp [e]
lemma MonoCondition.up {n : (R → F) → ℕ} (h : MonoCondition Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    MonoCondition (Γ.up c') 0 n := by
  have := hz.out
  refine MonoCondition.congr ((h.sum' (c' := 1) (m := z) (fun _ : Unit => none) (fun _ k _ => min k z)
    (by simp [subringInProof_5]; omega) (by simp) (by simp) (by omega)).mono (by rw [zero_add, sq]; nlinarith)
    ((powBoundLe (by omega)).trans (by simp [RealDepData.up, RealDepData.logHeightLeFinrank_2]))) fun ω => by simp [min_eq_left (hn ω)]
lemma subringAlgebraicNumbers.computableGt_2 {p : (R → F) → Prop} (h : subringAlgebraicNumbers Γ c ν) (hp : MonoCondition Γ c' p) (g : N → α) (d : α) :
    subringAlgebraicNumbers Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have hs := hp.sum' (c' := 0) (fun _ : Unit => none) (fun _ q _ => if q then 1 else 0)
    (by simp [subringInProof_5])
    (by simp) (fun q _ => by by_cases hq : q <;> simp [hq]) one_pos
  rw [show (fun ω => if p ω then g (ν ω) else d) = fun ω =>
    if (∑ _ : Unit, if p ω then 1 else 0) = 1 then g (ν ω) else d from
    funext fun ω => by simp]
  exact ((hs.evalEqZero h).map fun q => if q.1 = 1 then g q.2 else d).mono
    ((monomialLeK 2).trans (powBoundLe (by omega)))
    ((addBound_80 le_rfl le_rfl).trans (powBoundLe (by omega)))

end LevelReduction
end
end ArithmeticProofFramework.DyadicCycleBound
