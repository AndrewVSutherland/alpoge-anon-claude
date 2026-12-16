module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.Specialize

@[expose] public section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.PrimeCharPCondition
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem qMemDep_3 {Q : idealMvPowerSeries K dep} {γ γ' : ℝ} (hQ : Q ∈ submoduleDep p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ submoduleDep p dep K ω γ' := by
  rw [submoduleDep, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show asIdealEqP p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem qMemSubmoduleDep_8 {c m m' : ℕ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ submoduleDep p dep K ω ((m' * c : ℕ) : ℝ) :=
  qMemDep_3 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem mulMemSubmoduleDep_3 {c m m' : ℕ} {Q R : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω ((m * c : ℕ) : ℝ))
    (hR : R ∈ submoduleDep p dep K ω ((m' * c : ℕ) : ℝ)) : Q * R ∈ submoduleDep p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  qMemDep_3 (mulMemDep hQ hR) (le_of_eq (by push_cast; ring))

theorem powMemSubmoduleDep_3 {c m : ℕ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω ((m * c : ℕ) : ℝ)) (N : ℕ) :
    Q ^ N ∈ submoduleDep p dep K ω ((N * m * c : ℕ) : ℝ) :=
  qMemDep_3 (powMemDep hQ N) (le_of_eq (by push_cast; ring))

theorem prodMemSubmoduleDep_4 {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → idealMvPowerSeries K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ submoduleDep p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ submoduleDep p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
      simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0
    simpa using h1
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mulMemSubmoduleDep_3 (hf i (mem_insert_self i s)) (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end Arithmetic.V.DegreeOneTransfer.PrimeCharPCondition

namespace Arithmetic.V.DegreeOneTransfer
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Finset Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer.PrimeCharPCondition

theorem descendedBlowupData : PrimeSubmoduleCondition_4 := by
  intro d a c G
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + G i + d * G i)) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg hallImpl F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + G i + d * G i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : MatrixCoeffCarrier K n ι, y ∈ submoduleDep p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ submoduleDep p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → MatrixCoeffCarrier K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a := ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have hUnivIdentity_5 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i => by
    calc ∑ _i' ∈ univ.erase i, G i * 1 ≤ ∑ _i' : Fin d, G i * 1 := sum_le_sum_of_subset (erase_subset _ _)
      _ = d * G i := by simp
  have hWmem : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      submoduleDep p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    prodMemSubmoduleDep_4 _ (fun i' => w i' ^ G i) (fun _ => G i * 1)
      fun i' _ => powMemSubmoduleDep_3 (u _ (hallImpl i').2.2.2.1) (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d), B j' i ∈ submoduleDep p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 (powMemSubmoduleDep_3 (u _ (hallImpl i).2.1) (a + G i)) (hWmem i))
        (Nat.add_le_add (Nat.mul_one _).le (hUnivIdentity_5 i))
    · exact qMemSubmoduleDep_8 (powMemSubmoduleDep_3 (u _ (hallImpl i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i => by
    rw [hS]; exact single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have triMapIntCastEq : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have hSubmoduleDepIdentity : ∀ j' : ℕ, F j' ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := fun j' => by
    rw [hF, hS]
    exact mulMemSubmoduleDep_3 (u _ hg) (prodMemSubmoduleDep_4 univ _ _ fun i _ => hfac j' i)
  refine ⟨qMemSubmoduleDep_8 (hSubmoduleDepIdentity _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + G j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ G j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g * ∏ i ∈ univ.erase j, B j i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t j * h j + w j * v j := ⟨_, rfl⟩
  have hBj : B j j = h j ^ a := by rw [hB]; simp
  have hAddEqPow_4 : B (j + 1) j = ℓ j ^ N * W := by rw [hB, hN, hW]; simp
  have hBDistinct : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := by
    intro i hi
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    rw [hB]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have subfieldInProof_128 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hBj, hR]; ring
  have hAddEqPow_3 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hAddEqPow_4, hR, prod_congr rfl hBDistinct]; ring
  have hProdEqPow : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have hNsmulMemIdentity : R ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 (u _ hg) (prodMemSubmoduleDep_4 _ _ _ fun i _ => hfac j i)) (by omega)
  have maximalIdealValuation_2 : W ∈ submoduleDep p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]; exact qMemSubmoduleDep_8 (hWmem j) ((hUnivIdentity_5 j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (mulMemSubmoduleDep_3 (u _ (hallImpl j).2.2.1) (u _ (hallImpl j).1))
      (mulMemSubmoduleDep_3 (u _ (hallImpl j).2.2.2.1) (u _ (hallImpl j).2.2.2.2.1))
  have hNS : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have hPointSubmoduleBound : (∏ i, w i) ^ G j ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have adicAbvInProof : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (hallImpl j).2.2.2.2.2))
  have eReal_10 : R * h j ^ a ∈ T := by rw [← subfieldInProof_128]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hgeom := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [hAddEqPow_3]; linear_combination (-(R * W)) * hgeom
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul adicAbvInProof ?_) ?_
  ·
    have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        submoduleDep p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hiN := mem_range.1 hi
      exact qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 (powMemSubmoduleDep_3 (u _ (hallImpl j).2.1) i) (powMemSubmoduleDep_3 hxm _))
        (by omega)
    exact qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 hNsmulMemIdentity maximalIdealValuation_2) hsum) (by omega)
  ·
    rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) * ((N.choose m : ℕ) : MatrixCoeffCarrier K n ι)) =
      N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      mulMemSubmoduleDep_3 (u _ (hallImpl j).2.2.2.1) (u _ (hallImpl j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul eReal_10 ?_
      exact qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 maximalIdealValuation_2
        (powMemSubmoduleDep_3 (u _ (hallImpl j).2.2.1) _)) (powMemSubmoduleDep_3 (u _ (hallImpl j).1) r)) (powMemSubmoduleDep_3 hwv _))
        (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
        (w j ^ G j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← hProdEqPow]
      refine Submodule.mul_mem_mul hPointSubmoduleBound ?_
      have intermediateFieldAdjoin_53 : t j * h j ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        mulMemSubmoduleDep_3 (u _ (hallImpl j).2.2.1) (u _ (hallImpl j).1)
      exact qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 hNsmulMemIdentity (powMemSubmoduleDep_3 intermediateFieldAdjoin_53 m))
        (powMemSubmoduleDep_3 (u _ (hallImpl j).2.2.2.1) s)) (powMemSubmoduleDep_3 (u _ (hallImpl j).2.2.2.2.1) _))
        (by omega)

end Arithmetic.V.DegreeOneTransfer
