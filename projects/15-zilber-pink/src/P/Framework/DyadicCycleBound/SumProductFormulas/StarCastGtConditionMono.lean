module

public import P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective
public import P.Framework.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType
import P.Framework.DyadicCycleBound.SparseCompaction.CastSuccCharTwo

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
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma MatrixOverCondition.filterLeB (f : MatrixOverCondition) (hV : V.SubringLamCondition D lo hi) (v) : idealEqLog D (f.ev v) ≤ 2 := by
  rcases f with f | c <;> simp only [MatrixOverCondition.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (SignTypeExactsCondition.coe _).filterLeB.trans one_le_two
  · split_ifs
    exacts [monoBound ((hV c.1).2.2 _), by norm_num]
lemma MatrixOverCondition.epImpl (f : MatrixOverCondition) (hV : V.SubringLamCondition D lo hi) (v) : CoeffSupportCondition lo hi (f.ev v) := by
  rcases f with f | c <;> simp only [MatrixOverCondition.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (SignTypeExactsCondition.coe _).epImpl
  · split_ifs
    exacts [monoInProof_3 _ (hV c.1).1 (hV c.1).2.1, SignTypeExactsCondition.ackMembership.epImpl]

lemma submoduleInProof_14.filterLeB {Φ : (ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) (hV : V.SubringLamCondition D lo hi) (x) :
    idealEqLog D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := h
  rw [e]
  calc _ ≤ ∑ _a : A → F, ∏ _c : C, (2 : ℝ) := (sumBound_2 _ _).trans <| sum_le_sum fun a _ =>
        (prodBound _ _).trans <|
          prod_le_prod₀ (fun c _ => valueNonneg _ _) fun c _ => (rel c).filterLeB hV _
    _ = 2 ^ (card A + card C) := by simp [Fintype.card_fun, ZMod.card, pow_add]
    _ ≤ 2 ^ (2 * s) := pow_le_pow_right₀ one_le_two (by omega)
lemma submoduleInProof_14.epImpl {Φ : (ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) (hV : V.SubringLamCondition D lo hi) (x) : CoeffSupportCondition lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, e⟩ := h
  rw [e]
  exact CoeffSupportCondition.mprInProof fun a _ => CoeffSupportCondition.inlMemInr fun c _ => (rel c).epImpl hV _
omit V in
lemma Val.valInProof_9 : Val.aevalEqZero_2.SubringLamCondition D lo hi :=
  fun t => t.elim

lemma submoduleGt_15 [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F}
    {o : (ι → F) → Fin w → F}
    (ha : ∀ j, CompCondition (a · j)) (ho : ∀ i, CompCondition (o · i)) :
    submoduleInProof_14 (1000 * (card J + w + 1)) fun x => adjoinEqTop (normedFieldEqNorm (o x) = wt (a x)) :=
  submoduleInProof_27 (CardNatAbsCondition.countImpl ha ho) (by omega)
lemma submoduleGtSum_2 [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, CompCondition (a · j i)) (ho : ∀ i, CompCondition (o · i)) :
    submoduleInProof_14 (1000 * (card J * (v + 1) + w + 1)) fun x => adjoinEqTop (normedFieldEqNorm (o x) = ∑ j, normedFieldEqNorm (a x j)) :=
  submoduleInProof_27 (CardNatAbsCondition.submoduleGtSum_3 ha ho) (by generalize card J * (v + 1) = m; omega)
lemma sumGt_7 {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, CompCondition (a · j)) (σ : ℕ)
    (hJImpl : card J ≤ 2 ^ T) : subalgebraInProof_7 (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : zMod T → ι → F =>
      adjoinEqTop (∑ g, wt (a (x g)) ≤ σ) :=
  submoduleArg (CardNatAbsCondition.sqrtLeAdd ha σ hJImpl) (by generalize card J + (T + 1) ^ 2 = m; omega) fun _ => rfl
lemma submoduleGt_28 [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F}
    (ha : ∀ i, CompCondition (a · i)) (ho : ∀ i, CompCondition (o · i)) :
    submoduleInProof_14 (1000 * (n + w + 1)) fun x => adjoinEqTop (∀ j, o x j = adjoinEqTop (j.1 < normedFieldEqNorm (a x))) :=
  submoduleInProof_27 (CardNatAbsCondition.submoduleGt_24 ha ho) (by omega)

namespace StarCastGtCondition
variable {Φ Ψ : I → (zMod T → ι → F) → submoduleInProof_3}
lemma subringLinearMap {Θ : (zMod T → ι → F) → submoduleInProof_3} (h : subalgebraInProof_7 s Θ) : StarCastGtCondition s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, fun _ _ => Empty.elim, by simp,
    argRelGt (f := (· ∘ Sum.inr)) h fun i => CompCondition.existsArithmeticAbelianHeights (Sum.inr i), fun _ _ => rfl⟩
lemma detLog {f : (ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s f) :
    StarCastGtCondition s 0 fun (_ : I) (x : zMod T → ι → F) => ∏ g, f (x g) :=
  subringLinearMap (submoduleArg (prodGt_3 (submoduleGt_5 h fun i => ((0 : zMod T), i))) le_rfl fun x => by simp)
lemma mono (h : StarCastGtCondition s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : StarCastGtCondition s' α' Ψ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  exact ⟨D, _, Θ, d, hD.trans b, submoduleArg hΘ a fun _ => rfl, fun i x => Eq.trans (r i x) (e i x)⟩
lemma evalEqZero_3 {I' : Type} (h : StarCastGtCondition s α Φ) (r : I' → I) : StarCastGtCondition s α fun i => Φ (r i) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := h
  exact ⟨D, _, Θ, fun i => d (r i), hD, hΘ, fun i => e (r i)⟩
lemma comp (h : StarCastGtCondition s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, CompCondition (f · i)) :
    StarCastGtCondition s α fun i x => Φ i fun g => f (x g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, argRelGt (f := fun z => Sum.elim (z ∘ Sum.inl) (f (z ∘ Sum.inr))) hΘ ?_,
    fun i x => r _ _⟩
  rintro (c | i)
  exacts [CompCondition.existsArithmeticAbelianHeights (Sum.inl c), (hf i).supportEqAlgebraMap Sum.inr]
lemma supportEqAlgebraMap (h : StarCastGtCondition s α Φ) (r : ι → κ) : StarCastGtCondition s α fun i x => Φ i fun g j => x g (r j) :=
  h.comp (fun z j => z (r j)) fun j => CompCondition.existsArithmeticAbelianHeights (r j)
lemma mul (h : StarCastGtCondition s α Φ) (h' : StarCastGtCondition s' α' Ψ) : StarCastGtCondition (s + s') (α + α') fun i x => Φ i x * Ψ i x := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  obtain ⟨D', _, carrierInProof, d', hD', hCarrierBound, r'⟩ := h'
  refine ⟨D ⊕ D', _, _, fun i g => Sum.elim (d i g) (d' i g), by rw [Fintype.card_sum]; omega,
    matrixIdentity_25 (argRelGt (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) hΘ ?_)
      (argRelGt (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr)) hCarrierBound ?_),
    fun i x => congrArg₂ (· * ·) (r i x) (r' i x)⟩
  all_goals rintro (c | j) <;> exact CompCondition.existsArithmeticAbelianHeights _
lemma inlMemInr {J : Type} [Fintype J] {Φ : J → I → (zMod T → ι → F) → submoduleInProof_3} (h : ∀ j, StarCastGtCondition s α (Φ j)) :
    StarCastGtCondition (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key (S : Finset J) : StarCastGtCondition (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := by
    induction S using Finset.induction_on with
    | empty => exact (detLog (oneGt (s := 0))).mono (by simp) (by simp) fun _ _ => by simp
    | @insert a S ha ih =>
      exact ((h a).mul ih).mono (by simp [ha, add_mul, add_comm]) (by simp [ha, add_mul, add_comm])
        fun i x => (prod_insert (f := (Φ · i x)) ha).symm
  simpa using key univ
lemma mprInProof [Fintype κ] {Φ : I → (zMod T → ι ⊕ κ → F) → submoduleInProof_3} (h : StarCastGtCondition s α Φ) :
    StarCastGtCondition (card κ + s) α fun i x => ∑ b : zMod T → κ → F, Φ i fun g => Sum.elim (x g) (b g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, elimGt_2 (argRelGt (f := fun z =>
    Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr))) hΘ ?_),
    fun i x => sum_congr rfl fun b _ => r i _⟩
  rintro (c | i | k) <;> exact CompCondition.existsArithmeticAbelianHeights _
lemma fullEqSingle [Fintype κ] {Φ : I → (zMod T → ι ⊕ κ → F) → submoduleInProof_3} (h : StarCastGtCondition s α Φ) (c : I → zMod T → κ → F) :
    StarCastGtCondition s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D ⊕ κ, _, _, fun i g => Sum.elim (d i g) (c i g), by rw [Fintype.card_sum]; omega,
    argRelGt (f := fun z =>
      Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl ∘ Sum.inr))) hΘ ?_,
    fun i x => r i _⟩
  rintro (a | i | k) <;> exact CompCondition.existsArithmeticAbelianHeights _
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @StarCastGtCondition V _ _ _ s α Φ) : @StarCastGtCondition V' _ _ _ s α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := H
  exact ⟨D, _, Θ, d, hD, subalgebraInProof_7.lift' h hΘ, r⟩
lemma subInProof_9 [Fintype κ] (powerSeries : 10 ^ 8 ≤ T) {f : I → (zMod T × κ → F) → submoduleInProof_3}
    (h : ∀ i, SubmoduleValCondition (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    StarCastGtCondition (x * T ^ 4) (x * T ^ 2) fun i (y : zMod T → κ → F) => f i fun p => y p.1 p.2 := by
  have T1 : 100000000 ≤ T := by simpa using powerSeries
  have := T.lt_two_pow_self
  obtain ⟨D, _, Θ, hD, hΘ, hU⟩ :=
    matrixInProof_403 κ T x (T + 2) (by rw [pow_succ, pow_succ]; omega) (by omega)
  choose d hd using fun i => hU (f i) (h i)
  refine ⟨D, _, Θ, d, hD.trans ?_, submoduleArg hΘ ?_ fun _ => rfl, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ x * T ^ 2 := by nlinarith [Nat.mul_le_mul_left (x * T) (show 600 ≤ T by omega)]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ x * T ^ 4 := by nlinarith [Nat.mul_le_mul_left (x * T ^ 3) (show 54000000 ≤ T by omega)]
lemma instMulIdentityCard [Fintype κ] (powerSeries : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ]
    {Φ : I → (zMod T → ι ⊕ κ → F) → submoduleInProof_3} (H : StarCastGtCondition s α Φ)
    (r : μ → ι) (G : I → (zMod T × μ → F) → zMod T × κ → F) (h : ∀ i, submoduleInProof_4 (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : StarCastGtCondition (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) := by
  have hp := subInProof_9 (κ := μ ⊕ κ) powerSeries
    (fun i => submoduleGt_5 (V₀ := Val.aevalEqZero_2) (h i) (Equiv.prodSumDistrib _ _ _).symm)
    (by simpa using h1) h2
  refine (((hp.supportEqAlgebraMap (Sum.map r id)).mul H).mprInProof).mono (Nat.add_le_add_right (by omega) _) le_rfl
    fun i y => (sum_congr rfl fun b _ => ?_).trans (sumIdentity_4
      (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) fun b => Φ i fun g => Sum.elim (y g) (b g))
  try dsimp only
  congr 1
  exact propextExactsEq ⟨fun e => by ext g k; exact congrFun e (g, k), by rintro rfl; rfl⟩
end StarCastGtCondition

end
end ArithmeticProofFramework.DyadicCycleBound
