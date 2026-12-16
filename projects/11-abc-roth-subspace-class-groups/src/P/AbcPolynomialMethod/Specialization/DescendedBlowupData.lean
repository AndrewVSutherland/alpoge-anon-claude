import P.AbcPolynomialMethod.Specialization.Specialize

noncomputable section

namespace ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Finset
open ExplicitBounds.SharpInequalityReduction (ExplicitBoundsCarrier_2)

section Degree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
private theorem qMemDep_3 {Q : idealMvPowerSeries K dep} {γ γ' : ℝ} (hQ : Q ∈ submoduleDep p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ submoduleDep p dep K ω γ' := by
  rw [submoduleDep, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show asIdealEqP p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem qMemSubmoduleDep_8 {c m m' : ℕ} {Q : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ submoduleDep p dep K ω ((m' * c : ℕ) : ℝ) :=
  qMemDep_3 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem mulMemSubmoduleDep_3 {c m m' : ℕ} {Q R : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep p dep K ω ((m * c : ℕ) : ℝ)) (hR : R ∈ submoduleDep p dep K ω ((m' * c : ℕ) : ℝ)) :
    Q * R ∈ submoduleDep p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  qMemDep_3 (mulMemDep hQ hR) (le_of_eq (by push_cast; ring))

theorem powMemSubmoduleDep_3 {c m : ℕ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω ((m * c : ℕ) : ℝ))
    (N : ℕ) : Q ^ N ∈ submoduleDep p dep K ω ((N * m * c : ℕ) : ℝ) :=
  qMemDep_3 (powMemDep hQ N) (le_of_eq (by push_cast; ring))

theorem prodMemSubmoduleDep_4 {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → idealMvPowerSeries K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ submoduleDep p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ submoduleDep p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mulMemSubmoduleDep_3 (hf i (mem_insert_self i s))
      (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end Degree

theorem descendedBlowupData (d a c : ℕ) (G : Fin d → ℕ) : ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type)
    [Field K] (n : ℕ) (I : Submodule K (ExplicitBoundsCarrier_2 K n ι)) (g : ExplicitBoundsCarrier_2 K n ι)
    (h ℓ t w v : Fin d → ExplicitBoundsCarrier_2 K n ι),
    g ∈ submoduleDep p _ K 1 c →
    (∀ i, h i ∈ submoduleDep p _ K 1 c ∧ ℓ i ∈ submoduleDep p _ K 1 c ∧ t i ∈ submoduleDep p _ K 1 c ∧ w i ∈ submoduleDep p _ K 1 c ∧
      v i ∈ submoduleDep p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
    let F : ℕ → ExplicitBoundsCarrier_2 K n ι := fun j => g * ∏ i : Fin d,
      if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
    ∀ j : Fin d, F (j + 1) ∈ submoduleDep p _ K 1 k ∧
      F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) *
        submoduleDep p _ K 1 k := by
  set S := ∑ i : Fin d, (a + G i + d * G i)
  refine ⟨(1 + 4 * S) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg hallImpl F j
  have hc : ∀ y : ExplicitBoundsCarrier_2 K n ι, y ∈ submoduleDep p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ submoduleDep p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  replace hg := hc _ hg
  choose hh hℓ ht hw hvImpl hI using hallImpl
  replace hh := fun i => hc _ (hh i)
  replace hℓ := fun i => hc _ (hℓ i)
  replace ht := fun i => hc _ (ht i)
  replace hw := fun i => hc _ (hw i)
  replace hvImpl := fun i => hc _ (hvImpl i)
  set B : ℕ → Fin d → ExplicitBoundsCarrier_2 K n ι := fun j' i =>
    if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a with hB
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun _ => rfl
  have hUnivIdentity_5 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i =>
    (sum_le_sum_of_subset (erase_subset _ _)).trans (by simp)
  have hWmem : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      submoduleDep p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    prodMemSubmoduleDep_4 _ _ _ fun i' _ => powMemSubmoduleDep_3 (hw i') (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ submoduleDep p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    simp only [hB]
    split_ifs
    · exact qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 (powMemSubmoduleDep_3 (hℓ i) (a + G i)) (hWmem i))
        (by have := hUnivIdentity_5 i; omega)
    · exact qMemSubmoduleDep_8 (powMemSubmoduleDep_3 (hh i) a) (by omega)
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i =>
    single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have triMapIntCastEq : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := sum_le_sum_of_subset (erase_subset _ _)
  refine ⟨qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 hg (prodMemSubmoduleDep_4 univ _ _ fun i _ => hfac _ i))
    (by omega), ?_⟩
  set N := a + G j
  set W := ∏ i' ∈ univ.erase j, w i' ^ G j
  set R := g * ∏ i ∈ univ.erase j, B j i with hR
  set x := t j * h j + w j * v j with hx
  have hBDistinct : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := fun i hi => by
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    simp only [hB, show (i : ℕ) < j + 1 ↔ (i : ℕ) < j by omega]
  have subfieldInProof_128 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR]; simp [hB]; ring
  have hAddEqPow_3 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR, prod_congr rfl hBDistinct]; simp [hB]; ring
  have hProdEqPow : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have hNsmulMemIdentity : R ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 hg (prodMemSubmoduleDep_4 _ _ _ fun i _ => hfac j i)) (by omega)
  have maximalIdealValuation_2 : W ∈ submoduleDep p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) :=
    qMemSubmoduleDep_8 (hWmem j) (by have := hUnivIdentity_5 j; have := he j; omega)
  have intermediateFieldAdjoin_53 := mulMemSubmoduleDep_3 (ht j) (hh j)
  have hwv := mulMemSubmoduleDep_3 (hw j) (hvImpl j)
  have hxm : x ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := Submodule.add_mem _ intermediateFieldAdjoin_53 hwv
  have hNS : N ≤ S := by have := he j; omega
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have hPointSubmoduleBound : (∏ i, w i) ^ G j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have adicAbvInProof : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hI j))
  have eReal_10 : R * h j ^ a ∈ T := subfieldInProof_128 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [hAddEqPow_3]; linear_combination (-(R * W)) * geom_sum₂_mul (ℓ j) x N
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul adicAbvInProof ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        submoduleDep p (fun _ : ι => n) K 1 ((2 * N * c : ℕ) : ℝ) :=
      Submodule.sum_mem _ fun i hi => qMemSubmoduleDep_8
        (mulMemSubmoduleDep_3 (powMemSubmoduleDep_3 (hℓ j) i) (powMemSubmoduleDep_3 hxm _))
        (by have := mem_range.1 hi; omega)
    exact qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 hNsmulMemIdentity maximalIdealValuation_2) hsum) (by omega)
  rw [hx, add_pow, mul_sum (range (N + 1))]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [mul_comm _ ((N.choose m : ℕ) : ExplicitBoundsCarrier_2 K n ι), ← mul_assoc, mul_comm (R * W), mul_assoc,
    ← nsmul_eq_mul]
  refine nsmul_mem ?_ _
  by_cases ham : a ≤ m
  · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
    rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
      R * h j ^ a * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
    exact Submodule.mul_mem_mul eReal_10 <| qMemSubmoduleDep_8
      (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 maximalIdealValuation_2 (powMemSubmoduleDep_3 (ht j) _))
        (powMemSubmoduleDep_3 (hh j) r)) (powMemSubmoduleDep_3 hwv _)) (by omega)
  · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
    rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
      w j ^ G j * W * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← hProdEqPow]
    exact Submodule.mul_mem_mul hPointSubmoduleBound <| qMemSubmoduleDep_8
      (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 hNsmulMemIdentity (powMemSubmoduleDep_3 intermediateFieldAdjoin_53 m))
        (powMemSubmoduleDep_3 (hw j) s)) (powMemSubmoduleDep_3 (hvImpl j) _)) (by omega)

end ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition
