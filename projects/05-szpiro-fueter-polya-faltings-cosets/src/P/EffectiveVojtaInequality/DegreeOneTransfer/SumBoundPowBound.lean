module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.EffectiveFormLiftCondition
public import P.EffectiveVojtaInequality.DegreeOneTransfer.DescendedBlowupData

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Finset Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer.PrimeCharPCondition

private theorem powBoundInProof_1488 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) :
    (b + 2) ^ (b + 2) ≤ G' b := by
  have hb : b ≤ G b := (Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hL.1.2 b))
  calc (b + 2) ^ (b + 2) ≤ G^[1] b := hL.1.2 b
    _ ≤ G^[99] b := hL.1.1.monotone_iterate_of_le_map hb (by norm_num)
    _ ≤ G' b := hL.2 b

private theorem sumBound_181 (d a c : ℕ) (Γ : Fin d → ℕ) :
    (1 + 4 * ∑ i, (a + Γ i + d * Γ i)) * c ≤
      (d + a + c + ∑ i, Γ i + 2) ^ (d + a + c + ∑ i, Γ i + 2) := by
  have hS : ∑ i, (a + Γ i + d * Γ i) = d * a + (d + 1) * ∑ i, Γ i := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    ring
  rw [hS]
  generalize ∑ i, Γ i = s
  obtain ⟨b, hb⟩ : ∃ b, b = d + a + c + s := ⟨_, rfl⟩
  rw [← hb]
  calc (1 + 4 * (d * a + (d + 1) * s)) * c ≤ (1 + 4 * (b * b + (b + 1) * b)) * b := by
        gcongr <;> omega
    _ ≤ (b + 2) ^ (b + 2) := by
      rcases Nat.lt_or_ge b 2 with h | h
      · interval_cases b <;> norm_num
      · have h4 : (1 + 4 * (b * b + (b + 1) * b)) * b + (b ^ 4 + 20 * b ^ 2 + 31 * b + 16) =
            (b + 2) ^ 4 := by ring
        exact (by omega : _ ≤ (b + 2) ^ 4).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem sumBoundPowBound : LiftSubmoduleMatrixCondition_3 := by
  intro G G' hL d a c Γ
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + Γ i + d * Γ i)) * c,
    (sumBound_181 d a c Γ).trans (powBoundInProof_1488 hL _), ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg hallImpl F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + Γ i + d * Γ i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : MatrixCoeffCarrier K n ι, y ∈ submoduleDep p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ submoduleDep p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → MatrixCoeffCarrier K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + Γ i) * ∏ i' ∈ univ.erase i, w i' ^ Γ i else h i ^ a :=
    ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have hUnivIdentity_5 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ d * Γ i := fun i => by
    calc ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ ∑ _i' : Fin d, Γ i * 1 :=
          sum_le_sum_of_subset (erase_subset _ _)
      _ = d * Γ i := by simp
  have hWmem : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ Γ i ∈
      submoduleDep p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, Γ i * 1) * c : ℕ) : ℝ) := fun i =>
    prodMemSubmoduleDep_4 _ (fun i' => w i' ^ Γ i) (fun _ => Γ i * 1)
      fun i' _ => powMemSubmoduleDep_3 (u _ (hallImpl i').2.2.2.1) (Γ i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ submoduleDep p (fun _ : ι => n) K 1 (((a + Γ i + d * Γ i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact qMemSubmoduleDep_8
        (mulMemSubmoduleDep_3 (powMemSubmoduleDep_3 (u _ (hallImpl i).2.1) (a + Γ i)) (hWmem i))
        (Nat.add_le_add (Nat.mul_one _).le (hUnivIdentity_5 i))
    · exact qMemSubmoduleDep_8 (powMemSubmoduleDep_3 (u _ (hallImpl i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + Γ i + d * Γ i ≤ S := fun i => by
    rw [hS]
    exact single_le_sum (f := fun i => a + Γ i + d * Γ i) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
  have triMapIntCastEq : ∑ i ∈ univ.erase j, (a + Γ i + d * Γ i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have hSubmoduleDepIdentity : ∀ j' : ℕ, F j' ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    fun j' => by
    rw [hF, hS]
    exact mulMemSubmoduleDep_3 (u _ hg) (prodMemSubmoduleDep_4 univ _ _ fun i _ => hfac j' i)
  refine ⟨qMemSubmoduleDep_8 (hSubmoduleDepIdentity _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + Γ j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ Γ j := ⟨_, rfl⟩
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
  have hProdEqPow : (∏ i, w i) ^ Γ j = w j ^ Γ j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ Γ j) (mem_univ j)]
  have hNsmulMemIdentity : R ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact qMemSubmoduleDep_8
      (mulMemSubmoduleDep_3 (u _ hg) (prodMemSubmoduleDep_4 _ _ _ fun i _ => hfac j i)) (by omega)
  have maximalIdealValuation_2 : W ∈ submoduleDep p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]
    exact qMemSubmoduleDep_8 (hWmem j) ((hUnivIdentity_5 j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (mulMemSubmoduleDep_3 (u _ (hallImpl j).2.2.1) (u _ (hallImpl j).1))
      (mulMemSubmoduleDep_3 (u _ (hallImpl j).2.2.2.1) (u _ (hallImpl j).2.2.2.2.1))
  have hNS : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have hPointSubmoduleBound : (∏ i, w i) ^ Γ j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have adicAbvInProof : ℓ j - x ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (hallImpl j).2.2.2.2.2))
  have eReal_10 : R * h j ^ a ∈ T := by
    rw [← subfieldInProof_128]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hgeom := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [hAddEqPow_3]; linear_combination (-(R * W)) * hgeom
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul adicAbvInProof ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        submoduleDep p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hiN := mem_range.1 hi
      exact qMemSubmoduleDep_8
        (mulMemSubmoduleDep_3 (powMemSubmoduleDep_3 (u _ (hallImpl j).2.1) i) (powMemSubmoduleDep_3 hxm _))
        (by omega)
    exact qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 hNsmulMemIdentity maximalIdealValuation_2) hsum) (by omega)
  · rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) *
        ((N.choose m : ℕ) : MatrixCoeffCarrier K n ι)) =
        N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by
        rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      mulMemSubmoduleDep_3 (u _ (hallImpl j).2.2.2.1) (u _ (hallImpl j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul eReal_10 ?_
      exact qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 maximalIdealValuation_2
        (powMemSubmoduleDep_3 (u _ (hallImpl j).2.2.1) _)) (powMemSubmoduleDep_3 (u _ (hallImpl j).1) r))
        (powMemSubmoduleDep_3 hwv _)) (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = Γ j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (Γ j + s)) =
        (w j ^ Γ j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (Γ j + s)) by ring, ← hProdEqPow]
      refine Submodule.mul_mem_mul hPointSubmoduleBound ?_
      have intermediateFieldAdjoin_53 : t j * h j ∈ submoduleDep p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        mulMemSubmoduleDep_3 (u _ (hallImpl j).2.2.1) (u _ (hallImpl j).1)
      exact qMemSubmoduleDep_8 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 (mulMemSubmoduleDep_3 hNsmulMemIdentity
        (powMemSubmoduleDep_3 intermediateFieldAdjoin_53 m)) (powMemSubmoduleDep_3 (u _ (hallImpl j).2.2.2.1) s))
        (powMemSubmoduleDep_3 (u _ (hallImpl j).2.2.2.2.1) _)) (by omega)

end Arithmetic.V.EffectiveForm.ModelProximityRelations
