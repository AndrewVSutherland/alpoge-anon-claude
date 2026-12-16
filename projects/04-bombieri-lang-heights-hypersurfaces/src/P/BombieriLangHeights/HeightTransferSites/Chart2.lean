import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.DiophantineApplications.AbcStatementSettings.Pair

noncomputable section

namespace Arithmetic.HeightTransfer.ValuationNatAbsCondition

open MvPolynomial NumberField Height AbcStatement V.EffectiveForm Module Classical

variable {K : Type} [Field K] {M : ℕ} (x : Fin (M + 1) → K)

def inlMemCone {R : Type} [One R] (y : Fin (M + 1) → R) (b : Fin (M + 1)) : R := if x b = 0 then 1 else y b

def aevalElim : MvPolynomial (Fin (M + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (M + 1)) ℤ :=
  aeval fun b => if x b = 0 then 0 else X b

variable {x}

theorem ifNegEq {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b ≠ 0) : inlMemCone x y b = y b :=
  if_neg h

theorem oneIdentity_342 {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b = 0) : inlMemCone x y b = 1 :=
  if_pos h

theorem valueNeZero_297 (b : Fin (M + 1)) : inlMemCone x x b ≠ 0 := by
  unfold inlMemCone
  split_ifs with h
  exacts [one_ne_zero, h]

theorem existsOne (hx : x 0 = 1) (b : Fin (M + 1)) :
    ∃ c, x c ≠ 0 ∧ ∀ (R : Type) [One R] (y : Fin (M + 1) → R), y 0 = 1 → inlMemCone x y b = y c := by
  by_cases h : x b = 0
  · exact ⟨0, hx ▸ one_ne_zero, fun _ _ y hy => (oneIdentity_342 y h).trans hy.symm⟩
  · exact ⟨b, h, fun _ _ y _ => ifNegEq y h⟩

theorem aevalIdentity_491 {R : Type} [CommRing R] {y z : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (hz : ∀ b, x b ≠ 0 → z b = y b) (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval z (aevalElim x p) = aeval y p := by
  rw [aevalElim, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext b
  split_ifs with hb
  · rw [map_zero, h b hb]
  · rw [aeval_X, hz b hb]

theorem aevalIdentity_168 {R : Type} [CommRing R] {y : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval (inlMemCone x y) (aevalElim x p) = aeval y p :=
  aevalIdentity_491 h (fun _ hb => ifNegEq y hb) p

theorem aevalElimIsHomogeneous {p : MvPolynomial (Fin (M + 1)) ℤ} {e : ℕ} (h : p.IsHomogeneous e) :
    (aevalElim x p).IsHomogeneous e := by
  have := h.aeval (n := 1) (fun b => if x b = 0 then (0 : MvPolynomial (Fin (M + 1)) ℤ) else X b) fun b => by
    split_ifs
    exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]
  rwa [one_mul] at this

theorem addSubgroupInProof_10 {p : MvPolynomial (Fin (M + 1)) ℤ} {g : ℕ} (h : Bounded g p) : Bounded (g + g * 1) (aevalElim x p) :=
  (boundedDegree_2 _ _ g 1 p 0).2.2.2.2.2.2.2.2.2.2.2.1 h _ fun b => by
    split_ifs
    exacts [(boundedDegree_2 _ Unit 1 1 0 0).2.1, (boundedDegree_2 _ Unit 1 1 0 0).2.2.1 b]

variable {F : Type} [Field F] {y : Fin (M + 1) → F}

theorem mvPolynomialEqZero_3 (h : Specialises x y) (b : Fin (M + 1)) (hb : x b = 0) : y b = 0 := by
  simpa using h (X b) (by simpa using hb)

theorem valuationEqOne_15 (h : Specialises x y) (hx : x 0 = 1) : y 0 = 1 := by
  have := h (X 0 - 1) (by simp [hx])
  simpa [sub_eq_zero] using this

theorem specialisesGtElim (h : Specialises x y) : Specialises (inlMemCone x x) (inlMemCone x y) := fun f hf => by
  have key : ∀ (R : Type) [CommRing R] (z : Fin (M + 1) → R),
      aeval z (aeval (inlMemCone x (X : _ → MvPolynomial (Fin (M + 1)) ℤ)) f) = aeval (inlMemCone x z) f := fun R _ z => by
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext b
    unfold inlMemCone
    split_ifs <;> simp
  rw [← key] at hf ⊢
  exact h _ hf

theorem logHeightIdentity_15 [NumberField F] (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) :
    logHeight (inlMemCone x y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : inlMemCone x y = y ∘ fun b => if x b = 0 then 0 else b := funext fun b => by
      simp only [inlMemCone, Function.comp]
      split_ifs <;> simp [hy]
    rw [this]
    exact logHeight_comp_le _ _
  · have : y = Matrix.vecCons 0 (inlMemCone x y) ∘ fun b => if x b = 0 then 0 else b.succ := funext fun b => by
      simp only [Function.comp]
      split_ifs with hb
      · simp [h₀ b hb]
      · simp [ifNegEq y hb]
    calc logHeight y = _ := congrArg logHeight this
      _ ≤ _ := logHeight_comp_le _ _
      _ = _ := logHeight_cons_zero _

theorem powIff_12 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (hx : x 0 = 1)
    (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) (a : Γ) (e : ℕ) :
    (∃ b, a < v (inlMemCone x y b) ^ e) ↔ ∃ b, a < v (y b) ^ e := by
  refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ⟨b, hb.trans_le (pow_le_pow_left' ?_ e)⟩⟩
  · obtain ⟨c, -, hc⟩ := existsOne hx b
    exact ⟨c, by rwa [hc F y hy] at hb⟩
  · by_cases h : x b = 0
    · simp [h₀ b h]
    · rw [ifNegEq y h]

abbrev evalEqZero [CharZero K] (hx : x 0 = 1) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) {n r : ℕ}
    (D : Basis (Fin n) K (Derivation ℚ K K)) {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
    (hB : ∀ j, (B j).IsHomogeneous (e j)) (ne : ∃ j, aeval x (B j) ≠ 0) : Pair where
  K := K
  M := M
  x := inlMemCone x x
  x_zero := (ifNegEq x (hx ▸ one_ne_zero)).trans hx
  x_ne := valueNeZero_297
  hIntermediateFieldEqTop := by
    refine top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨b, rfl⟩
    by_cases h : x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, ifNegEq x h⟩
  n := n
  aevalEqPolynomial := D
  r := r
  g j := aevalElim x (B j)
  deg := e
  homogeneous j := aevalElimIsHomogeneous (hB j)
  proper := ne.imp fun j hj => by rwa [aevalIdentity_168 fun _ h => h]

theorem chartImpl (hx : x 0 = 1) (O : ValuationSubring K) (b : Fin (M + 1)) (h : ∀ i, inlMemCone x x i / inlMemCone x x b ∈ O) :
    ∃ c, x c ≠ 0 ∧ inlMemCone x x b = x c ∧ (∀ i, x i / x c ∈ O) ∧
      ∀ p, aeval (fun i => inlMemCone x x i / inlMemCone x x b) (aevalElim x p) = aeval (fun i => x i / x c) p := by
  obtain ⟨c, hc, e⟩ := existsOne hx b
  replace e := e K x hx
  refine ⟨c, hc, e, fun i => ?_, aevalIdentity_491 (fun i hi => by rw [hi, zero_div]) fun i hi => by rw [ifNegEq x hi, e]⟩
  by_cases hi : x i = 0
  · rw [hi, zero_div]
    exact zero_mem _
  · simpa only [ifNegEq x hi, e] using h i

end Arithmetic.HeightTransfer.ValuationNatAbsCondition
