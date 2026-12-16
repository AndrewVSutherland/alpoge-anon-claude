module
public import P.ThetaIntegralModels.SiegelModularForms.BoundedDegree
public import P.ThetaIntegralModels.SiegelModularForms.ArithmeticAbelianHeights
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Arithmetic.AbelianHeights.SpecialLinearGroupData

variable {α : Type} [Primcodable α] {g M r k H E C δ : α → ℕ}

private theorem primrecInProof : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrecFactorial : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem primrecInProof_23 : Primrec arithmeticAbelianHeights_20 := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrecInProof.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (primrecInProof.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (primrecInProof.comp .id (.const 2))) (primrecInProof.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (primrecInProof.comp h2 .id) (.const 1))

private theorem primrecGtRange_2 {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun a n => ∑ i ∈ Finset.range n, f a i := by
  have hg : Primrec₂ fun (a : α) (p : ℕ × ℕ) => p.2 + f a p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd))
  refine (Primrec.nat_rec (.const 0) hg).of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem primrecGt_25 (hg : Primrec g) : Primrec fun a => evalSubmoduleSubfield (g a) :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp hg (Primrec.nat_add.comp hg (.const 1))) (.const 2)

private theorem primrecGtPow_6 (hM : Primrec M) : Primrec fun a => 8 * M a ^ 2 :=
  Primrec.nat_mul.comp (.const 8) (primrecInProof.comp hM (.const 2))

private theorem primrecGt_32 (hg : Primrec g) (hM : Primrec M) :
    Primrec fun a => factorialInProof_90 (g a) (M a) := by
  have hp : Primrec fun a => M a ^ (2 * g a) := primrecInProof.comp hM (Primrec.nat_mul.comp (.const 2) hg)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrecFactorial.comp hp)
    (primrecInProof.comp (primrecGtPow_6 hM) hp)) (primrecInProof.comp (primrecGtPow_6 hM) (.const 2))

private theorem primrecGt_20 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => factorialInProof_80 (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) (primrecGt_32 hg hM))
    (primrecGtPow_6 hM)) (primrecInProof.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 3) hC) hk) hr) (primrecGt_25 hg))

private theorem primrecGt_27 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => factorialInProof_65 (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp hr hk)
    (Primrec.nat_sub.comp (primrecGt_20 hg hM hr hk hC) (.const 1))

private theorem primrecGt_29 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => factorialInProof_89 (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hD := primrecGt_25 hg
  have hW := primrecGt_27 hg hM hr hk hC
  have h1 : Primrec fun a => 2 ^ (evalSubmoduleSubfield (g a) * r a) :=
    primrecInProof.comp (.const 2) (Primrec.nat_mul.comp hD hr)
  have h2 : Primrec fun a => (2 ^ evalSubmoduleSubfield (g a) * H a) ^ factorialInProof_65 (g a) (M a) (r a) (k a) (C a) :=
    primrecInProof.comp (Primrec.nat_mul.comp (primrecInProof.comp (.const 2) hD) hH) hW
  have h3 : Primrec fun a => (C a * (factorialInProof_65 (g a) (M a) (r a) (k a) (C a) + 1) + 1) ^
      ((E a + evalSubmoduleSubfield (g a)) * factorialInProof_65 (g a) (M a) (r a) (k a) (C a) + evalSubmoduleSubfield (g a) * r a) :=
    primrecInProof.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hC (Primrec.nat_add.comp hW (.const 1)))
      (.const 1)) (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp hE hD) hW)
        (Primrec.nat_mul.comp hD hr))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) h3

private theorem primrecGt_28 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => ackGt_3 (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hS : Primrec fun a => factorialInProof_80 (g a) (M a) (r a) (k a) (C a) ^ (r a - 1) :=
    primrecInProof.comp (primrecGt_20 hg hM hr hk hC) (Primrec.nat_sub.comp hr (.const 1))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hS hS)
    (Primrec.nat_add.comp (primrecGt_29 hg hM hr hk hH hE hC) (.const 1))

private theorem primrecGt_33 (hg : Primrec g) (hM : Primrec M) (hk : Primrec k) (hH : Primrec H)
    (hE : Primrec E) (hC : Primrec C) (hδ : Primrec δ) :
    Primrec fun a => arithmeticAllDegreesForm_5 (g a) (M a) (k a) (H a) (E a) (C a) (δ a) := by
  have hr : Primrec fun a => evalSubmoduleSubfield (g a) + 2 := Primrec.nat_add.comp (primrecGt_25 hg) (.const 2)
  have hW := primrecGt_27 hg hM hr hk hC
  exact Primrec.nat_add.comp hW
    (Primrec.nat_mul.comp (primrecGt_28 hg hM hr hk hH hE hC) (primrecInProof.comp hδ hW))

private theorem primrecInProof_85 : Primrec arithmeticAbelianHeights_23 :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (primrecGt_25 .id) (.const 1))
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp .id (.const 1)))

private theorem primrecInProof_79 : Primrec arithmeticAbelianHeights_25 :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (primrecGt_25 .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) primrecInProof_85)
      (Primrec.nat_mul.comp (.const 2) (primrecGt_25 .id))) (.const 4))

private theorem primrecInProof_57 : Primrec factorialInProof_67 :=
  Primrec.nat_mul.comp (primrecFactorial.comp (Primrec.nat_add.comp (primrecGt_25 .id) (.const 1)))
    (primrecInProof.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (primrecGt_25 .id) .id) (.const 1))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) primrecInProof_85)
        (Primrec.nat_mul.comp (.const 2) (primrecGt_25 .id))) (.const 4))))

private theorem primrecInProof_84 : Primrec arithmeticAbelianHeights_27 :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (primrecGt_25 .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))

private theorem primrecInProof_39 : Primrec factorialInProof_69 :=
  Primrec.nat_mul.comp primrecFactorial (primrecInProof.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (primrecGt_25 .id) .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))))

private theorem primrecInProof_82 : Primrec₂ arithmeticAbelianHeights_13 := by
  have hD : Primrec fun p : ℕ × ℕ => arithmeticAbelianHeights_20 p.1 ^ 2 :=
    primrecInProof.comp (primrecInProof_23.comp .fst) (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 2 * p.2 ^ (2 * p.1) * (2 + 2 * arithmeticAbelianHeights_20 p.1 ^ 2) ^ p.1 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrecInProof.comp .snd (Primrec.nat_mul.comp (.const 2) .fst)))
      (primrecInProof.comp (Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp (.const 2) hD)) .fst))
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1
    (primrecInProof.comp .snd (.const 2))) hD) (.const 1)

private theorem primrecInProof_36 : Primrec₂ (arithmeticExplicitInequalities_2 arithmeticAbelianHeights_13) := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 := .fst
  have hM : Primrec fun p : ℕ × ℕ => p.2 := .snd
  have hC : Primrec fun p : ℕ × ℕ => max 1 (arithmeticAbelianHeights_13 p.1 p.2) :=
    Primrec.nat_max.comp (.const 1) primrecInProof_82
  have hg' : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hg (.const 1)
  have hC' : Primrec fun p : ℕ × ℕ => max 1 (arithmeticAbelianHeights_13 (p.1 + 1) p.2) :=
    Primrec.nat_max.comp (.const 1) (primrecInProof_82.comp hg' hM)
  have hD := primrecGt_25 hg
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (primrecGt_33 hg hM (.const 1) (primrecInProof.comp (.const 2) hg) (.const 0) hC (.const 1))
    (primrecGt_33 hg hM (primrecInProof_85.comp hg) (primrecInProof_57.comp hg) (primrecInProof_79.comp hg) hC
      (primrecInProof.comp hM (Primrec.nat_mul.comp (.const 2) hD))))
    (primrecGt_33 hg hM (Primrec.nat_add.comp hg (.const 2)) (primrecInProof_39.comp hg) (primrecInProof_84.comp hg)
      hC (primrecInProof.comp hM hg)))
    (primrecGt_33 hg' hM (.const 1) (primrecInProof.comp (.const 2) hg') (.const 0) hC' (.const 1))

theorem computableInProof_36 : Computable (rangeSlope arithmeticAbelianHeights_13) := by
  have h : Primrec₂ fun t g : ℕ => ∑ M ∈ Finset.range (t + 1), arithmeticExplicitInequalities_2 arithmeticAbelianHeights_13 g M :=
    (primrecGtRange_2 primrecInProof_36).comp .snd (Primrec.nat_add.comp .fst (.const 1))
  exact ((primrecGtRange_2 h).comp .id (Primrec.nat_add.comp .id (.const 2))).to_comp

end Arithmetic.AbelianHeights.SpecialLinearGroupData
