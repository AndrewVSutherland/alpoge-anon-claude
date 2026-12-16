import Mathlib

set_option autoImplicit false
noncomputable section
namespace UniformBounds.InvZeroIsEmptyIffIsAlgebraicTheory
open Submodule Set
variable {Ω R ι τ κ : Type} [Field Ω] [Field R] [Algebra Ω R] {U : Submodule Ω R}
theorem ofRealIdentity_4 {a b : R} {i j : ℕ} (ha : a ∈ U ^ i) (hb : b ∈ U ^ j) : a * b ∈ U ^ (i + j) := by
  rw [pow_add]
  exact mul_mem_mul ha hb
theorem oneMemPow (o : 1 ∈ U) (n : ℕ) : 1 ∈ U ^ n := by simpa using pow_mem_pow U o n
theorem finsuppAntidiagIffDegree (o : 1 ∈ U) {a : R} {i j : ℕ} (ha : a ∈ U ^ i) (l : i ≤ j) : a ∈ U ^ j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le l
  simpa using ofRealIdentity_4 ha (oneMemPow o t)
theorem pm {a : R} {i : ℕ} (ha : a ∈ U ^ i) (n : ℕ) : a ^ n ∈ U ^ (i * n) := by
  rw [pow_mul]
  exact pow_mem_pow _ ha n
theorem factorialEqZ (o : 1 ∈ U) {S : Set R} (h : S ⊆ U) {a : R} (m : a ∈ IntermediateField.adjoin Ω S) : ∃ (c : ℕ) (d : R), d ≠ 0 ∧ d ∈ U ^ c ∧ d * a ∈ U ^ c := by
  induction m using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨1, 1, one_ne_zero, oneMemPow o 1, by rw [pow_one, one_mul]; exact h hx⟩
  | algebraMap x => exact ⟨0, 1, one_ne_zero, oneMemPow o 0, by rw [mul_comm, ← Algebra.smul_def]; exact smul_mem _ _ (oneMemPow o 0)⟩
  | add x y _ _ p q =>
    obtain ⟨c, d, d0, d1, d2⟩ := p
    obtain ⟨c', d', e0, e1, e2⟩ := q
    refine ⟨c + c', d * d', mul_ne_zero d0 e0, ofRealIdentity_4 d1 e1, ?_⟩
    rw [show d * d' * (x + y) = d * x * d' + d * (d' * y) by ring]
    exact add_mem (ofRealIdentity_4 d2 e1) (ofRealIdentity_4 d1 e2)
  | inv x _ p =>
    obtain ⟨c, d, d0, d1, d2⟩ := p
    by_cases z : x = 0
    · exact ⟨c, d, d0, d1, by rw [z, inv_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨c, d * x, mul_ne_zero d0 z, d2, by rwa [mul_inv_cancel_right₀ z]⟩
  | mul x y _ _ p q =>
    obtain ⟨c, d, d0, d1, d2⟩ := p
    obtain ⟨c', d', e0, e1, e2⟩ := q
    exact ⟨c + c', d * d', mul_ne_zero d0 e0, ofRealIdentity_4 d1 e1, by rw [mul_mul_mul_comm]; exact ofRealIdentity_4 d2 e2⟩
theorem valuationEqAeval (o : 1 ∈ U) {S : Set R} (h : S ⊆ U) (top : IntermediateField.adjoin Ω S = ⊤) {T : Set R} (f : T.Finite) :
    ∃ (c : ℕ) (d : R), d ≠ 0 ∧ d ∈ U ^ c ∧ ∀ a ∈ T, d * a ∈ U ^ c := by
  induction T, f using Set.Finite.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, oneMemPow o 0, fun _ m => m.elim⟩
  | @insert a T _ _ ih =>
    obtain ⟨c, d, d0, d1, d2⟩ := factorialEqZ o h (a := a) (top.ge trivial)
    obtain ⟨c', d', e0, e1, e2⟩ := ih
    refine ⟨c + c', d * d', mul_ne_zero d0 e0, ofRealIdentity_4 d1 e1, fun b m => ?_⟩
    rcases m with rfl | m
    · rw [mul_right_comm]
      exact ofRealIdentity_4 d2 e1
    · rw [mul_assoc]
      exact ofRealIdentity_4 d1 (e2 b m)
theorem aevalEqSpan (δ : Derivation ℤ R R) (hδ : ∀ c, δ (algebraMap Ω R c) ∈ range (algebraMap Ω R)) (d : R) (B : Submodule Ω R) {S : Set R}
    (h : ∀ a ∈ S, d * a ∈ B ∧ d * δ a ∈ B) {a : R} (m : a ∈ span Ω S) : d * a ∈ B ∧ d * δ a ∈ B := by
  induction m using span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ p q =>
    rw [map_add, mul_add, mul_add]
    exact ⟨add_mem p.1 q.1, add_mem p.2 q.2⟩
  | smul c x _ p =>
    obtain ⟨c', e⟩ := hδ c
    have : d * δ (c • x) = c • (d * δ x) + c' • (d * x) := by
      rw [Algebra.smul_def, δ.leibniz, ← e]
      simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    rw [this, mul_smul_comm]
    exact ⟨smul_mem _ _ p.1, add_mem (smul_mem _ _ p.2) (smul_mem _ _ p.1)⟩
theorem powIdentity_141 (δ : Derivation ℤ R R) {θ : R} (n0 : θ ≠ 0) (L : ℕ) : δ (θ ^ L) = L * θ ^ L * (δ θ / θ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, δ.leibniz, ih, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    field_simp
    ring
theorem specialisesElim [Finite ι] [Finite τ] (x : ι → R) (hU : U = span Ω (range x)) (o : 1 ∈ U) (top : IntermediateField.adjoin Ω (range x) = ⊤) {θ : R} (valueNeZero_6 : θ ≠ 0)
    (δ : τ → Derivation ℤ R R) (hδ : ∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) {V : Submodule Ω R} (fg : V.FG) :
    ∃ (c : ℕ) (d : R), d ≠ 0 ∧ d ∈ U ^ c ∧ ∀ L k n : ℕ, ∀ v ∈ V, ∀ u ∈ U ^ n, (∃ w ∈ U ^ (n + 3 * c), θ ^ L * d ^ k * w = v * (θ ^ L * d ^ (k + 3) * u)) ∧
      ∀ a, (∃ w ∈ U ^ (n + 3 * c), θ ^ L * d ^ k * w = δ a v * (θ ^ L * d ^ (k + 3) * u)) ∧
        ∃ w ∈ U ^ (n + 3 * c), θ ^ L * d ^ k * w = v * δ a (θ ^ L * d ^ (k + 3) * u) := by
  obtain ⟨S, rfl⟩ := fg
  have xU : range x ⊆ U := hU ▸ subset_span
  obtain ⟨c, d, d0, d1, h⟩ := valuationEqAeval o xU top ((S.finite_toSet.union (finite_range fun p : τ × S => δ p.1 p.2)).union
    ((finite_range fun p : τ × ι => δ p.1 (x p.2)).union (finite_range fun a => δ a θ / θ)))
  have v1 : ∀ v ∈ span Ω (S : Set R), d * v ∈ U ^ c := fun v m =>
    (aevalEqSpan 0 (fun _ => ⟨0, map_zero _⟩) d _ (fun a s => ⟨h a (.inl (.inl s)), by simp⟩) m).1
  have v2 : ∀ a, ∀ v ∈ span Ω (S : Set R), d * δ a v ∈ U ^ c := fun a v m =>
    (aevalEqSpan (δ a) (hδ a) d _ (fun b s => ⟨h b (.inl (.inl s)), h _ (.inl (.inr ⟨(a, ⟨b, s⟩), rfl⟩))⟩) m).2
  have u1 : ∀ a, ∀ w ∈ U, d * δ a w ∈ U ^ (c + 1) := fun a w m => (aevalEqSpan (δ a) (hδ a) d _ (S := range x) (by
    rintro _ ⟨i, rfl⟩
    exact ⟨ofRealIdentity_4 d1 (by rw [pow_one]; exact xU ⟨i, rfl⟩), finsuppAntidiagIffDegree o (h _ (.inr (.inl ⟨(a, i), rfl⟩))) (Nat.le_succ c)⟩) (hU ▸ m)).2
  have primrecGtUnpair : ∀ a n, ∀ w ∈ U ^ n, d * δ a w ∈ U ^ (c + n) := fun a n => by
    induction n with
    | zero =>
      intro w m
      rw [pow_zero, one_eq_span] at m
      exact (aevalEqSpan (δ a) (hδ a) d _ (fun b (s : b = 1) => by rw [s]; simpa using d1) m).2
    | succ n ih =>
      intro w m
      rw [pow_succ] at m
      refine Submodule.mul_induction_on m (fun p hp q hq => ?_) fun p q hp hq => ?_
      · rw [(δ a).leibniz, smul_eq_mul, smul_eq_mul, show d * (p * δ a q + q * δ a p) = p * (d * δ a q) + d * δ a p * q by ring]
        exact add_mem (finsuppAntidiagIffDegree o (ofRealIdentity_4 hp (u1 a q hq)) (by omega)) (finsuppAntidiagIffDegree o (ofRealIdentity_4 (ih p hp) (j := 1) (by rwa [pow_one])) (by omega))
      · rw [map_add, mul_add]
        exact add_mem hp hq
  refine ⟨c, d, d0, d1, fun L k n v hvImpl u hu => ⟨⟨d * d * (d * v) * u, finsuppAntidiagIffDegree o (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 d1 d1) (v1 v hvImpl)) hu) (by omega), by ring⟩, fun a =>
    ⟨⟨d * d * (d * δ a v) * u, finsuppAntidiagIffDegree o (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 d1 d1) (v2 a v hvImpl)) hu) (by omega), by ring⟩,
      L • (d * (δ a θ / θ) * d * (d * v) * u) + (k + 3) • (d * δ a d * (d * v) * u) + d * (d * v) * (d * δ a u), add_mem (add_mem
        (nsmul_mem (finsuppAntidiagIffDegree o (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (h _ (.inr (.inr ⟨a, rfl⟩))) d1) (v1 v hvImpl)) hu) (by omega)) _)
        (nsmul_mem (finsuppAntidiagIffDegree o (ofRealIdentity_4 (ofRealIdentity_4 (primrecGtUnpair a c d d1) (v1 v hvImpl)) hu) (by omega)) _)) (finsuppAntidiagIffDegree o (ofRealIdentity_4 (ofRealIdentity_4 d1 (v1 v hvImpl)) (primrecGtUnpair a n u hu)) (by omega)), ?_⟩⟩⟩
  rw [(δ a).leibniz, (δ a).leibniz, powIdentity_141 _ valueNeZero_6, powIdentity_141 _ d0]
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem matrixEqOne_11 [Fintype κ] [DecidableEq κ] (D : κ → R → R) (f : Option κ → R) (f1 : f none = 1) (h0 : ∀ a, D a 1 = 0)
    (h : ∀ a b, D a (f (some b)) = if a = b then 1 else 0) : (Matrix.of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det = 1 := by
  have := Matrix.det_updateRow_sum (1 : Matrix (Option κ) (Option κ) R) none f
  rw [Matrix.det_one, f1, one_smul] at this
  refine Eq.trans (congrArg Matrix.det ?_) this
  ext a b
  rcases a with _ | a
  · rcases b with _ | b <;> simp [Finset.sum_apply, Matrix.one_apply]
  · rcases b with _ | b <;> simp [Matrix.updateRow_ne, Matrix.one_apply, f1, h0, h]
end UniformBounds.InvZeroIsEmptyIffIsAlgebraicTheory
