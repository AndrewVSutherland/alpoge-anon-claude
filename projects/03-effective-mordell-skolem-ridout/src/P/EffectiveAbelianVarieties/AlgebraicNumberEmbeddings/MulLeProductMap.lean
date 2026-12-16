import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers3
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMem
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.NormLeOne

namespace AlgebraicNumberSetting.MulLeProductMapTheory

open Filter PadicAlgClNormedFieldTheory Algebra.TensorProduct
open scoped TensorProduct

def AtTopPrimeCondition_2 (Φ : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicNumbers →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicNumbers →+* PadicAlgCl p) → Prop}

theorem AtTopPrimeCondition_2.mono (h : AtTopPrimeCondition_2 Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) : AtTopPrimeCondition_2 Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem AtTopPrimeCondition_2.depGt (h : AtTopPrimeCondition_2 Φ) (k : AtTopPrimeCondition_2 Ψ) : AtTopPrimeCondition_2 fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem AtTopPrimeCondition_2.subringLinearMap (k : ∀ p [Fact p.Prime] e, Ψ p e) : AtTopPrimeCondition_2 Ψ := .of_forall fun _ p _ _ e => k p e

theorem AtTopPrimeCondition_2.all {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime], (AlgebraicNumbers →+* PadicAlgCl p) → Prop}
    (h : ∀ j, AtTopPrimeCondition_2 (Φ j)) : AtTopPrimeCondition_2 fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : snocLast} [NumberField M]

theorem algebraMapGt_16 (z : M) : AtTopPrimeCondition_2 fun _ _ e => ‖e (algebraMap M AlgebraicNumbers z)‖ ≤ 1 :=
  (OverIndepCondition.normLeOneInProof_19 z).mono fun _ h p _ hp e => h p hp (e.comp (algebraMap M AlgebraicNumbers))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure PrimeAlgebraicNumbersPadicAlgClMul {p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) (r : ℝ) (w w' : R →ₐ[M] AlgebraicNumbers) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : AlgebraicNumbers →+* PadicAlgCl p} {r : ℝ} {w w' w'' : R →ₐ[M] AlgebraicNumbers}

omit [NumberField M] in
theorem PrimeAlgebraicNumbersPadicAlgClMul.symm (h : PrimeAlgebraicNumbersPadicAlgClMul x e r w w') : PrimeAlgebraicNumbersPadicAlgClMul x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem PrimeAlgebraicNumbersPadicAlgClMul.trans (h : PrimeAlgebraicNumbersPadicAlgClMul x e r w w') (k : PrimeAlgebraicNumbersPadicAlgClMul x e r w' w'') : PrimeAlgebraicNumbersPadicAlgClMul x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using add_memInProof (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem PrimeAlgebraicNumbersPadicAlgClMul.reflImpl (h : PrimeAlgebraicNumbersPadicAlgClMul x e r w w') (hr : 0 ≤ r) : PrimeAlgebraicNumbersPadicAlgClMul x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem mul_le' {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) : ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem mulBoundInProof_15 {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1) (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact add_memInProof (by simpa using mul_le' h1 h4) (by simpa using mul_le' h3 h2)

end

theorem evalBoundInProof (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) : AtTopPrimeCondition_2 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] AlgebraicNumbers, PrimeAlgebraicNumbersPadicAlgClMul x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .subringLinearMap fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (algebraMapGt_16 c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.depGt hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨add_memInProof (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact add_memInProof (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.depGt hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using mul_le' (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      mulBoundInProof_15 (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem productMapBound (hx : Algebra.adjoin M (Set.range x) = ⊤) (s : R ⊗[M] R) : AtTopPrimeCondition_2 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] AlgebraicNumbers, PrimeAlgebraicNumbersPadicAlgClMul x e r u u' → PrimeAlgebraicNumbersPadicAlgClMul x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .subringLinearMap fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((evalBoundInProof x hx a).depGt (evalBoundInProof x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using mul_le' (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      mulBoundInProof_15 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert mul_le' (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.depGt hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨b1Impl, b2Impl, b3Impl⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨add_memInProof a1 b1Impl, ?_, ?_⟩
    · convert add_memInProof a2 b2Impl using 2
      ring
    · convert add_memInProof a3 b3Impl using 2
      ring

end AlgebraicNumberSetting.MulLeProductMapTheory
