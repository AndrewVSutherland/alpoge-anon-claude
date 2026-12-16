module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.PolynomialGNonneg
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M]

set_option linter.unusedSectionVars false

theorem hqEq {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

theorem iteNeRightIff {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p :=
  (ite_ne_right_iff.1 h).1

def finrankBoundIffToSubring (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then equalityTensor S fun v => (z v).2 else
    if ∀ v, (z v).2 = m₀ then 1 else 0

private def rangeIffComap {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) :=
  {i | b (a i)}

private theorem encIdentity (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M)
      (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  classical
  refine ⟨fun P μ j => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm j) else m₀,
    fun P ν i => if h : #P = n₁ then (if hi : i ∈ P then ν (P.equivFinOfCardEq h ⟨i, hi⟩) else m₀)
      else m₀, fun P hP => ?_⟩
  simp only [dif_pos hP, funext_iff]
  refine ⟨fun μ μ' => ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩),
    fun h j => h _ ((P.equivFinOfCardEq hP).symm j).2⟩, fun ν ν' => ⟨fun h j => ?_,
    fun h i _ => by simp [h]⟩, fun ν i hi => by simp [hi]⟩
  simpa using h _ ((P.equivFinOfCardEq hP).symm j).2

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem prodMulDistribProdEqOneNotMem (z : ∀ v, Fin n → X v × M) :
    tensorPower n (finrankBoundIffToSubring b o S m₀ T) z = tensorPower n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ rangeIffComap (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ rangeIffComap (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [tensorPower, finrankBoundIffToSubring, equalityTensor, prod_mul_distrib, rangeIffComap, mem_filter, mem_univ, true_and]
  congr 1
  split_ifs with hc
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1
    · rw [ite_eq_left hi]; exact ite_eq_left fun u hu v hvImpl => hc.1 u hu v hvImpl i hi
    · rw [ite_eq_right hi]; exact ite_eq_left fun v => hc.2 v i hi
  · by_contra h
    have h' := fun i => prod_ne_zero_iff.1 h i (mem_univ i)
    refine hc ⟨fun u hu v hvImpl i hi => ?_, fun v i hi => ?_⟩
    · have := h' i; rw [ite_eq_left hi] at this; exact iteNeRightIff this u hu v hvImpl
    · have := h' i; rw [ite_eq_right hi] at this; exact iteNeRightIff this v

private theorem filterCongrProdNeZeroIffEq (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : tensorPower n T x ≠ 0) (v : V) : rangeIffComap (b v) (x v) = rangeIffComap (b o) (x o) := by
  unfold rangeIffComap
  exact filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem logIdentity_145 (φ : GNonnegMonoGNonnegData V) (wt : ∀ v, X v → ℝ) {τ : ∀ v, X v → ℕ}
    {x : ∀ v, Fin n → X v} (h : ∀ v, logLeFinrank (fun a => a) (x v) = τ v) :
    gNonneg (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) τ =
      gNonneg wt τ + #(rangeIffComap (b o) (x o)) * (φ.g S * Real.log (Fintype.card M)) := by
  rw [sumIdentity_38 _ h, sumIdentity_38 _ h]
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ hvImpl => by simp [hvImpl]) (by simp)]
  simp [rangeIffComap, ← sum_filter]

private theorem isUnitAeval_2 [Nonempty M] (φ : GNonnegMonoGNonnegData V) {Y : V → Type} [∀ v, Fintype (Y v)]
    {R : (∀ v, Y v) → ℚ} (h : R ≠ 0) (k : ℕ) : φ.val (tensorKroneckerProduct R (equalityTensor (A := Fin k → M) S)) =
      φ.val R + k * (φ.g S * Real.log (Fintype.card M)) := by
  rw [φ.unit S h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]; ring

private theorem unfoldGt_3 {A B : Type} [Fintype A] [Fintype B] (f : A → B) (c : B → Bool)
    {a a' : Fin n → A} (h : logLeFinrank (fun x => x) a = logLeFinrank (fun x => x) a') :
    #(rangeIffComap c fun i => f (a i)) = #(rangeIffComap c fun i => f (a' i)) := by
  have := congrFun (keySumIdentityEq (fun x => c (f x)) h) true
  unfold logLeFinrank at this; unfold rangeIffComap; convert this

theorem valueNeZero_139 (h0 : T ≠ 0) : finrankBoundIffToSubring b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [finrankBoundIffToSubring, equalityTensor] using hx⟩

theorem logIdentity_40 (φ : GNonnegMonoGNonnegData V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.sSupInProof_2 (finrankBoundIffToSubring b o S m₀ T) (fun v a => wt v a.1) =
      φ.sSupInProof_2 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M)
        else 0 := by
  classical
  haveI : Nonempty M := ⟨m₀⟩
  refine le_antisymm (φ.sBound_5 (valueNeZero_139 h0) fun n σ hσ => ?_)
    (φ.sBound_5 h0 fun n τ hτ => ?_)
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hσ
    have hzt := finProdFinEquivEq hz
    have hx : ∀ v, logLeFinrank (fun a => a) (fun i => (z v i).1) = logLeFinrank Prod.fst (z v) := fun _ => rfl
    rw [iteEqLeftEq _ _ hzt, prodMulDistribProdEqOneNotMem] at hz
    have hK : zMemRange (fun _ a => a) T n (fun v => logLeFinrank Prod.fst (z v)) ≠ 0 :=
      Function.ne_iff.2 ⟨_, by rw [iteEqLeftEq _ _ hx]; exact left_ne_zero_of_mul hz⟩
    obtain ⟨enc, dec, hcode⟩ := encIdentity m₀ n #(rangeIffComap (b o) fun i => (z o i).1)
    have := φ.mono (notForallProdEqZero (R := zMemRange (fun _ a => a) (finrankBoundIffToSubring b o S m₀ T) n σ)
      (T := tensorKroneckerProduct (zMemRange (fun _ a => a) T n fun v => logLeFinrank Prod.fst (z v)) (equalityTensor (A := Fin _ → M) S))
      (fun v a => (fun i => (a i).1, enc (rangeIffComap (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => logLeFinrank (fun a => a) a = σ v ∧ ∀ i ∉ rangeIffComap (b v) (fun i => (a i).1), (a i).2 = m₀)
      (fun y hy => ?hR) (fun y hy => ?hR0Impl)) hσ
    case hR =>
      simp only [tensorKroneckerProduct]
      rw [iteEqLeftEq _ _ fun v => (hy v).1, prodMulDistribProdEqOneNotMem,
        iteEqLeftEq (fun _ a => a) T (z := fun v i => (y v i).1)
          fun v => keySumIdentityEq Prod.fst ((hy v).1.trans (hzt v).symm)]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hPrimrecSuccEqZero_9 => ?_)
      have hm := filterCongrProdNeZeroIffEq hb hPrimrecSuccEqZero_9
      have hc := hcode _ (unfoldGt_3 Prod.fst (b o) ((hy o).1.trans (hzt o).symm))
      unfold equalityTensor; beta_reduce
      refine hqEq ⟨fun h u hu v hvImpl => ?_, fun h => ⟨fun u hu v hvImpl => ?_,
        fun v i hi => (hy v).2 i (by rwa [hm v])⟩⟩
      · rw [hm u, hm v]; exact (hc.1 _ _).2 (h.1 u hu v hvImpl)
      · have := h u hu v hvImpl; rw [hm u, hm v] at this; exact (hc.1 _ _).1 this
    case hR0Impl =>
      by_cases ht : ∀ v, logLeFinrank (fun a => a) (y v) = σ v
      · rw [iteEqLeftEq _ _ ht, prodMulDistribProdEqOneNotMem]
        by_cases hPrimrecSuccEqZero_9 : tensorPower n T (fun v i => (y v i).1) = 0
        · rw [hPrimrecSuccEqZero_9, zero_mul]
        refine mul_eq_zero_of_right _ (ite_eq_right fun h => hy fun v => ⟨ht v, fun i hi => ?_⟩)
        exact h.2 v i (by rwa [← filterCongrProdNeZeroIffEq hb hPrimrecSuccEqZero_9 v])
      · exact valueEqZero_70 _ _ ht
    refine le_trans ?_ (φ.addLeSSup (fun _ a => a) _ T n _ hK)
    rw [isUnitAeval_2 φ hK] at this
    rw [logIdentity_145 φ wt hx, sumIdentity_38 _ hzt, sumIdentity_38 wt hx]
    linarith
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hτ
    have hzt := finProdFinEquivEq hz
    obtain ⟨enc, dec, hcode⟩ := encIdentity m₀ n #(rangeIffComap (b o) (z o))
    refine Eq.trans_le ?eq (φ.addLeMul_3
      (R := tensorKroneckerProduct (zMemRange (fun _ a => a) T n τ) (equalityTensor (A := Fin #(rangeIffComap (b o) (z o)) → M) S))
      (fun v a i => (a.1 i, dec (rangeIffComap (b v) a.1) a.2 i)) (fun v a => logLeFinrank (fun a => a) a.1 = τ v)
      (fun x hx => ?hR) (fun x hx => ?hR0Impl) (fun x hx => (sumIdentity_38 wt hx).le)
      (valueNeZero_9 hτ (neIffArbitrary S)))
    case eq => rw [logIdentity_145 φ wt hzt, isUnitAeval_2 φ hτ]; ring
    case hR =>
      simp only [tensorKroneckerProduct]
      rw [iteEqLeftEq _ _ hx, prodMulDistribProdEqOneNotMem]
      dsimp only
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h0x => ?_)
      have hm := filterCongrProdNeZeroIffEq hb h0x
      have hc := hcode _ (unfoldGt_3 (fun a => a) (b o) (Eq.trans (hx o) (hzt o).symm))
      unfold equalityTensor; beta_reduce
      refine hqEq ⟨fun h => ⟨fun u hu v hvImpl i _ => by rw [hm u, hm v, h u hu v hvImpl],
        fun v i hi => by rw [hm v]; exact hc.2.2 _ i hi⟩, fun h u hu v hvImpl => (hc.2.1 _ _).1 ?_⟩
      intro i hi
      have := h.1 u hu v hvImpl i hi
      rwa [hm u, hm v] at this
    case hR0Impl =>
      simp only [tensorKroneckerProduct]
      rw [valueEqZero_70 _ _ hx, zero_mul]

end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
