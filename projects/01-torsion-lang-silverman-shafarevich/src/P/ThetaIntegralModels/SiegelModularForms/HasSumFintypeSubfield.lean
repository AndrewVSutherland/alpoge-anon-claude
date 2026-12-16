module
public import P.ThetaIntegralModels.SiegelModularForms.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

def leRfl_7 (j : Fin g) : arithmeticAbelianHeights g := ⟨(j, j), le_rfl⟩

def LeRflCondition (m : arithmeticAbelianHeights g → ℤ) : Prop :=
  ∀ p : arithmeticAbelianHeights g, 2 * |m p| ≤ m (leRfl_7 p.1.1) + m (leRfl_7 p.1.2)

def leRfl_4 (m : arithmeticAbelianHeights g → ℤ) : ℤ := ∑ j, m (leRfl_7 j)

def expInProof_22 (M d : ℕ) (m : arithmeticAbelianHeights g → ℤ) (x : arithmeticAbelianHeights_4 g → ℂ) : ℂ :=
  x none ^ d * exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * x (some p) / (M : ℂ) ^ 2)

def subfieldInProof_32 (M : ℕ) : Subfield ℂ := (IntermediateField.adjoin ℚ {expInProof_7 M}).toSubfield

def LeRflOpensCondition (L : Subfield ℂ) (M : ℕ) (F : subalgebraOpens g) : Prop :=
  ∃ (I : Type) (d : I → ℕ) (m : I → arithmeticAbelianHeights g → ℤ) (a : I → ℂ),
    (∀ i, a i ∈ L) ∧ (∀ i, LeRflCondition (m i)) ∧
    (∀ D B : ℕ, {i | d i ≤ D ∧ leRfl_4 (m i) ≤ B}.Finite) ∧
    ∀ x : opensInProof g, HasSum (fun i => a i * expInProof_22 M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * expInProof_22 M (d i) (m i) x.1‖

theorem leRflNonneg {m : arithmeticAbelianHeights g → ℤ} (h : LeRflCondition m) : 0 ≤ leRfl_4 m := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h1 : 2 * |m (leRfl_7 j)| ≤ m (leRfl_7 j) + m (leRfl_7 j) := h (leRfl_7 j)
  have h2 := abs_nonneg (m (leRfl_7 j))
  linarith

theorem LeRflCondition.add {m m' : arithmeticAbelianHeights g → ℤ} (h : LeRflCondition m)
    (h' : LeRflCondition m') : LeRflCondition (m + m') := by
  intro p
  have h1 := h p
  have h2 := h' p
  have h3 := abs_add_le (m p) (m' p)
  simp only [Pi.add_apply]
  linarith

theorem LeRflOpensCondition.mono {L L' : Subfield ℂ} {M : ℕ} {F : subalgebraOpens g} (h : L ≤ L') (hF : LeRflOpensCondition L M F) :
    LeRflOpensCondition L' M F := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  exact ⟨I, d, m, a, fun i => h (ha i), hm, hfin, hs⟩

private theorem arithmeticAbelianHeightsMap : LeRflCondition (0 : arithmeticAbelianHeights g → ℤ) := by
  intro p
  simp

private theorem powIdentity_661 (M d : ℕ) (x : arithmeticAbelianHeights_4 g → ℂ) :
    expInProof_22 M d (0 : arithmeticAbelianHeights g → ℤ) x = x none ^ d := by
  simp [expInProof_22]

theorem algebraMapSubalgebraOpens_4 {L : Subfield ℂ} (M : ℕ) {a : ℂ} (ha : a ∈ L) :
    LeRflOpensCondition L M (algebraMap ℂ (subalgebraOpens g) a) := by
  refine ⟨Unit, fun _ => 0, fun _ => 0, fun _ => a, fun _ => ha, fun _ => arithmeticAbelianHeightsMap,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have hvImpl : (algebraMap ℂ (subalgebraOpens g) a).1 x = a := rfl
  rw [hvImpl]
  convert hasSum_fintype (fun _ : Unit => a * expInProof_22 M 0 (0 : arithmeticAbelianHeights g → ℤ) x.1) using 1
  simp [powIdentity_661]

theorem subalgebraOpens_26 (L : Subfield ℂ) (M : ℕ) : LeRflOpensCondition L M (subalgebraOpens_8 g) := by
  refine ⟨Unit, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => L.one_mem, fun _ => arithmeticAbelianHeightsMap,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have hvImpl : (subalgebraOpens_8 g).1 x = x.1 none := rfl
  rw [hvImpl]
  convert hasSum_fintype (fun _ : Unit => 1 * expInProof_22 M 1 (0 : arithmeticAbelianHeights g → ℤ) x.1) using 1
  simp [powIdentity_661]

theorem LeRflOpensCondition.add {L : Subfield ℂ} {M : ℕ} {F G : subalgebraOpens g} (hF : LeRflOpensCondition L M F)
    (hG : LeRflOpensCondition L M G) : LeRflOpensCondition L M (F + G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  obtain ⟨J, d', m', a', ha', hm', hfin', hs'⟩ := hG
  refine ⟨I ⊕ J, Sum.elim d d', Sum.elim m m', Sum.elim a a', ?_, ?_, ?_, fun x => ?_⟩
  · rintro (i | j)
    exacts [ha i, ha' j]
  · rintro (i | j)
    exacts [hm i, hm' j]
  · intro D B
    refine (((hfin D B).image Sum.inl).union ((hfin' D B).image Sum.inr)).subset ?_
    rintro (i | j) hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hi, rfl⟩
  · have hvImpl : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [hvImpl]
    exact ⟨HasSum.sum (hs x).1 (hs' x).1, Summable.sum _ (hs x).2 (hs' x).2⟩

theorem LeRflOpensCondition.smul {L : Subfield ℂ} {M : ℕ} {F : subalgebraOpens g} (hF : LeRflOpensCondition L M F) {a : ℂ}
    (ha : a ∈ L) : LeRflOpensCondition L M (a • F) := by
  obtain ⟨I, d, m, b, hb, hm, hfin, hs⟩ := hF
  refine ⟨I, d, m, fun i => a * b i, fun i => L.mul_mem ha (hb i), hm, hfin, fun x => ?_⟩
  have hvImpl : (a • F).1 x = a * F.1 x := rfl
  rw [hvImpl]
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using (hs x).1.mul_left a
  · simpa only [mul_assoc, norm_mul] using (hs x).2.mul_left ‖a‖

private theorem expIdentity_228 {M : ℕ} (hM : M ≠ 0) (d : ℕ) (m : arithmeticAbelianHeights g → ℤ)
    (x : arithmeticAbelianHeights_4 g → ℂ) (p : arithmeticAbelianHeights g) :
    expInProof_22 M d m (x + ((M : ℂ) ^ 2) • Pi.single (some p) 1) = expInProof_22 M d m x := by
  set y : arithmeticAbelianHeights_4 g → ℂ := x + ((M : ℂ) ^ 2) • Pi.single (some p) 1 with hy
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hM)
  have htermImpl : ∀ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + if p = q then (m p : ℂ) else 0 := by
    intro q
    by_cases hq : p = q
    · subst hq
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true]
      field_simp
    · have hq' : (some q : arithmeticAbelianHeights_4 g) ≠ some p := fun e => hq (Option.some.inj e).symm
      simp [hy, hq, hq']
  have hsum : ∑ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      ∑ q, (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + (m p : ℂ) := by
    rw [Finset.sum_congr rfl fun q _ => htermImpl q, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have hnone : y none = x none := by
    simp [hy]
  have hexpImpl : exp (2 * Real.pi * I * (m p : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (m p : ℂ) = (m p : ℂ) * (2 * Real.pi * I) by ring]
    exact exp_int_mul_two_pi_mul_I (m p)
  unfold expInProof_22
  rw [hnone, hsum, mul_add, exp_add, hexpImpl, mul_one]

theorem LeRflOpensCondition.existsHsSym {L : Subfield ℂ} {M : ℕ} {F : subalgebraOpens g} (hF : LeRflOpensCondition L M F)
    (x : opensInProof g) (p : arithmeticAbelianHeights g) (hx : x.1 + ((M : ℂ) ^ 2) • Pi.single (some p) 1 ∈ opensInProof g) :
    F.1 ⟨_, hx⟩ = F.1 x := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hxx : (⟨_, hx⟩ : opensInProof g) = x := Subtype.ext (by simp)
    rw [hxx]
  obtain ⟨I, d, m, a, -, -, -, hs⟩ := hF
  have h1 := (hs ⟨_, hx⟩).1
  have h2 := (hs x).1
  simp only [expIdentity_228 hM] at h1
  exact h1.unique h2

end Arithmetic.AbelianHeights
