import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

namespace LengthFilterLeOfFnEqMapTheory

theorem addIdentity_123 {α : Type} (a b : submoduleInProof_6 α) : subalgebraMvPolynomial_2 (a ⊓ b) = subalgebraMvPolynomial_2 a + subalgebraMvPolynomial_2 b := rfl
theorem atomEqOne {α : Type} (a : α) : subalgebraMvPolynomial_2 (submoduleInProof_6.atom a) = 1 := rfl
theorem forAllDataIff {α : Type} (q : α → Prop) (a b : submoduleInProof_6 α) : (a ⊓ b).ForAllDataInProof q ↔ a.ForAllDataInProof q ∧ b.ForAllDataInProof q := Iff.rfl

theorem sumIdentity_49 {α : Type} (x₀ : submoduleInProof_6 α) : ∀ l : List (submoduleInProof_6 α), subalgebraMvPolynomial_2 (submoduleInProof_6.submoduleInProof_45 x₀ l) = subalgebraMvPolynomial_2 x₀ + (l.map subalgebraMvPolynomial_2).sum
  | [] => by simp [submoduleInProof_6.submoduleInProof_45]
  | a :: l => by
    have ih := sumIdentity_49 x₀ l
    simp only [submoduleInProof_6.submoduleInProof_45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, subalgebraMvPolynomial_2, ih]
    omega

theorem forAllData {α : Type} {q : α → Prop} (x₀ : submoduleInProof_6 α) (h₀ : x₀.ForAllDataInProof q) :
    ∀ l : List (submoduleInProof_6 α), (∀ w ∈ l, w.ForAllDataInProof q) → (submoduleInProof_6.submoduleInProof_45 x₀ l).ForAllDataInProof q
  | [], _ => by simpa [submoduleInProof_6.submoduleInProof_45] using h₀
  | a :: l, h => by
    have ih := forAllData x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [submoduleInProof_6.submoduleInProof_45] at ih ⊢
    simp only [List.foldr_cons, submoduleInProof_6.ForAllDataInProof]
    exact ⟨h a (by simp), ih⟩

theorem addBound_107 {ι V : Type} (o : V) (r : SubmoduleAtomRulesData ι V) (c : ℕ) (h : ∀ f ∈ r.pl, subalgebraMvPolynomial_2 f.P ≤ c) :
    subalgebraMvPolynomial_2 (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (MatrixSubmoduleArithmeticAction ι V), (∀ f ∈ L, subalgebraMvPolynomial_2 f.P ≤ c) →
      ((L.map fun f => f.P ⊓ submoduleInProof_6.atom (IhCases.t o {f.ϖ} (f.g + r.θ))).map subalgebraMvPolynomial_2).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, addIdentity_123, atomEqOne]
      nlinarith
  unfold SubmoduleAtomRulesData.K
  rw [sumIdentity_49, atomEqOne]
  exact Nat.add_le_add_left (key r.pl h) 1

theorem forAllData_4 {ι V : Type} (o : V) (r : SubmoduleAtomRulesData ι V) (q : IhCases ι V → Prop) (hc : q (IhCases.c r.ω r.γ))
    (hplImpl : ∀ f ∈ r.pl, f.P.ForAllDataInProof q ∧ q (IhCases.t o {f.ϖ} (f.g + r.θ))) : (r.K o).ForAllDataInProof q := by
  unfold SubmoduleAtomRulesData.K
  refine forAllData (q := q) (submoduleInProof_6.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (forAllDataIff q _ _).2 ⟨(hplImpl f hf).1, (hplImpl f hf).2⟩

section valueEqZero_23
variable {k s : ℕ}

private theorem valuePos_28 (hk : 1 ≤ k) : 0 < eCImpl k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCImpl; positivity

theorem oneBound_79 (hk : 1 ≤ k) : eCImpl k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCImpl
  rw [div_le_one (by positivity)]
  nlinarith

private theorem valueNonneg_52 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ mvPolynomialBound k s j := by
  have he := valuePos_28 hk
  unfold mvPolynomialBound mvPolynomialGt
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

theorem oneBound_84 (hk : 1 ≤ k) (j : ℕ) : mvPolynomialBound k s j ≤ 1 := by
  have he0 := valuePos_28 hk
  have he1 := oneBound_79 hk
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold mvPolynomialBound mvPolynomialGt
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ eCImpl k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem valueNonneg_66 (hk : 1 ≤ k) : 0 ≤ intermediateFieldInProof_2 k s := by
  unfold intermediateFieldInProof_2
  exact div_nonneg (mul_nonneg (valueNonneg_52 hk 1) (valuePos_28 hk).le) (by positivity)

theorem oneBound_35 (hk : 1 ≤ k) : intermediateFieldInProof_2 k s ≤ 1 := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold intermediateFieldInProof_2
  rw [div_le_one (by positivity)]
  have := mul_le_mul (oneBound_84 (s := s) hk 1) (oneBound_79 hk) (valuePos_28 hk).le zero_le_one
  nlinarith

theorem valueNonneg_93 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ intermediateFieldIoc k s j :=
  mul_nonneg (by positivity) (valueNonneg_66 hk)

theorem addBound_123 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : intermediateFieldIoc k s j ≤ 1 + 2 * k := by
  unfold intermediateFieldIoc
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := valueNonneg_66 (s := s) hk
  have h3 := oneBound_35 (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - intermediateFieldInProof_2 k s)]

theorem kBound_2 (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : maxIntermediateField k s j G ≤ k := by
  unfold maxIntermediateField maxInProof_7
  have hc := oneBound_84 (s := s) hk j
  have hc' := valueNonneg_52 (s := s) hk (j - 1)
  have hθ := valueNonneg_66 (s := s) hk
  have hG0Impl : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hEBound_2 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg hG0Impl (by linarith : (0 : ℝ) ≤ 2 * mvPolynomialBound k s (j - 1) + 4 * intermediateFieldInProof_2 k s),
    mul_le_mul_of_nonneg_left hc hG0Impl]

theorem valueNonneg_98 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ intermediateFieldInProof_14 k s j γ' := by
  unfold intermediateFieldInProof_14
  have := mul_nonneg (valueNonneg_52 (s := s) hk j) hγ
  have := valueNonneg_93 (s := s) hk j
  have := valueNonneg_66 (s := s) hk
  linarith

theorem powBoundInProof_207 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    intermediateFieldInProof_14 k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold intermediateFieldInProof_14
  have := mul_le_mul (oneBound_84 (s := s) hk j) hγ' hγ zero_le_one
  have := addBound_123 hk hs j
  have := oneBound_35 (s := s) hk
  linarith

theorem powLeConstantSizeC_2 (h11Impl : ConstantSizeCIntermediateField) (hk : 1 ≤ k) (hs : s ≤ k) : k ^ 2 + 2 * k + 2 ≤ constantSizeC k := by
  have := (h11Impl k s hk hs).2.2.2.2.2.1
  nlinarith

theorem addBound_69 (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith

end valueEqZero_23


section encodeBound
variable {ι V : Type}
theorem atomForAllData (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (IhCases.t z T θ : IhCases ι V).SubringLamCondition R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
theorem iffIffSubalgebra (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (IhCases.c ω γ : IhCases ι V).SubringLamCondition R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
theorem subalgebraIff_4 (A : Set V) (z : V) (T : Finset ι) (θ : ℝ) : (IhCases.t z T θ : IhCases ι V).subalgebraInProof A ↔ z ∈ A := Iff.rfl
theorem subalgebraInProof_56 (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (IhCases.c ω γ : IhCases ι V).subalgebraInProof A := trivial
end encodeBound

section subgroupElim_2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def elimInProof_51 (ι : Type) (s B : ℕ) : Set (elimInProof_6 ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}

def TwoFamGenSymData (ι κ φ : Type) (s B k : ℕ) (a : IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s B)) : Prop :=
  a.SubringLamCondition (constantSizeC k) ∧ a.subalgebraInProof (elimInProof_51 ι s B)

theorem inlMemElim (B : ℕ) : (Sum.inl () : elimInProof_6 ι s B) ∈ elimInProof_51 ι s B := by simp [elimInProof_51]
theorem inrMemElim (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : elimInProof_6 ι s B) ∈ elimInProof_51 ι s B := by simp [elimInProof_51]

theorem inrMembership_2 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : subgroupInProof ι κ φ s) ∈ subgroupInProof_10 κ i := by
  simp [subgroupInProof_10]
theorem inrMembership_3 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : subgroupInProof ι κ φ s) ∈ subgroupInProof_29 κ := by
  simp [subgroupInProof_29]

theorem subBound_18 (hR : 3 ≤ constantSizeC k) (x : CardZModCondition ι φ s k) (l : ι) :
    2 / (constantSizeC k : ℝ) ≤ (maxSubgroup x l : ℝ) ∧ (maxSubgroup x l : ℝ) ≤ 1 - 1 / (constantSizeC k : ℝ) := by
  have hvImpl : (x.1 l : ℕ) < constantSizeC k := (x.1 l).isLt
  have hm2Impl : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ constantSizeC k := by
    have : max 2 (x.1 l : ℕ) ≤ constantSizeC k - 1 := max_le (by omega) (by omega)
    omega
  have e : (maxSubgroup x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (constantSizeC k : ℝ) := by
    rw [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hR0Impl : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k by omega)
  have hMaxIdentity_6 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast hm2Impl
  have hMLeR_2 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ constantSizeC k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hMaxIdentity_6 hR0Impl.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hR0Impl]
  exact hMLeR_2

theorem oneIdentity_65 (x : CardZModCondition ι φ s k) (l : subgroupInProof ι κ φ s) : (∃ l', subgroupInProof_14 x l = maxSubgroup x l') ∨ subgroupInProof_14 x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

theorem oneIdentitySubBoundLe (hR : 3 ≤ constantSizeC k) (x : CardZModCondition ι φ s k) (l : subgroupInProof ι κ φ s) :
    2 / (constantSizeC k : ℝ) ≤ (subgroupInProof_14 x l : ℝ) ∧ (subgroupInProof_14 x l : ℝ) ≤ 1 := by
  have hR0Impl : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k by omega)
  have hR3 : (3 : ℝ) ≤ constantSizeC k := by exact_mod_cast hR
  rcases oneIdentity_65 x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := subBound_18 hR x l'
    have hp : 0 ≤ 1 / (constantSizeC k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hR0Impl]; linarith, le_rfl⟩

private theorem subgroupLeOne (hR : 3 ≤ constantSizeC k) (x : CardZModCondition ι φ s k) (l : subgroupInProof ι κ φ s) : subgroupInProof_14 x l ≤ 1 := by
  have := (oneIdentitySubBoundLe hR x l).2
  exact_mod_cast this

theorem powNonneg_4 (hk : 1 ≤ k) (x : CardZModCondition ι φ s k) (i : Fin s) : 0 ≤ subEvalIdentity x i ∧ subEvalIdentity x i ≤ (k : ℝ) ^ 2 := by
  have hR0Impl : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k from Nat.one_le_two_pow)
  have hvImpl : (x.2.1 i : ℕ) ≤ k * k * constantSizeC k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have hVrEqExp : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * constantSizeC k := by
    rw [sq]; exact_mod_cast hvImpl
  unfold subEvalIdentity
  exact ⟨by positivity, by rw [div_le_iff₀ hR0Impl]; exact hVrEqExp⟩


theorem elimEqCard_3 (i : Fin s) :
    subalgebraMvPolynomial_2 (singleIdentityLeD κ n i : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k)))) = 1 + (traceEnd ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k)))),
      (∀ b, subalgebraMvPolynomial_2 (f b) = 1) → ((L.map f).map subalgebraMvPolynomial_2).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold singleIdentityLeD
  rw [sumIdentity_49, atomEqOne, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem inrIdentity_6 (x : CardZModCondition ι φ s k) (i : Fin s) (P : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))))
    {f : MatrixSubmoduleArithmeticAction (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))} (hf : f ∈ (subgroupElim_4 κ n x i P).pl) :
    f.P = P ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = maxIntermediateField k s j (x.2.2.1 i f') := by
  simp only [subgroupElim_4, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

theorem kBound_3 (hφ : Fintype.card φ ≤ k) (x : CardZModCondition ι φ s k) (i : Fin s)
    (P : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k)))) : (subgroupElim_4 κ n x i P).pl.length ≤ k := by
  simp only [subgroupElim_4, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

theorem inlLeCard_2 (hφ : Fintype.card φ ≤ k) (x : CardZModCondition ι φ s k) (i : Fin s)
    (P : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k)))) :
    subalgebraMvPolynomial_2 ((subgroupElim_4 κ n x i P).K (.inl ())) ≤ 1 + k * (subalgebraMvPolynomial_2 P + (1 + (traceEnd ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := addBound_107 (Sum.inl ()) (subgroupElim_4 κ n x i P) (subalgebraMvPolynomial_2 P + (1 + (traceEnd ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(inrIdentity_6 x i P hf).1, addIdentity_123, addIdentity_123, elimEqCard_3]; exact le_rfl)
  have hl := kBound_3 (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem subgroupElimIdentity (x : CardZModCondition ι φ s k) (j : ℕ) : subgroupElim_3 κ n x (j + 1) =
    if h : j < s then subgroupElim_3 κ n x j ⊓ subgroupElim κ n x ⟨j, h⟩ else subgroupElim_3 κ n x j := rfl

theorem cardBound_103 (hφ : Fintype.card φ ≤ k) (x : CardZModCondition ι φ s k) : ∀ j : ℕ,
    subalgebraMvPolynomial_2 (subgroupElim_3 κ n x j) + (1 + (traceEnd ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (traceEnd ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := cardBound_103 hφ x j
    rw [subgroupElimIdentity]
    split_ifs with h
    · rw [addIdentity_123]
      have hK : subalgebraMvPolynomial_2 (subgroupElim κ n x ⟨j, h⟩) ≤
          1 + k * (subalgebraMvPolynomial_2 (subgroupElim_3 κ n x j) + (1 + (traceEnd ι n s k + 1) ^ Fintype.card ι) + 2) :=
        inlLeCard_2 hφ x ⟨j, h⟩ (subgroupElim_3 κ n x j)
      calc subalgebraMvPolynomial_2 (subgroupElim_3 κ n x j) + subalgebraMvPolynomial_2 (subgroupElim κ n x ⟨j, h⟩) + (1 + (traceEnd ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (subalgebraMvPolynomial_2 (subgroupElim_3 κ n x j) + (1 + (traceEnd ι n s k + 1) ^ Fintype.card ι) + 3) := addBound_69 _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (traceEnd ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (traceEnd ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem rangeIdentity_54 (x : CardZModCondition ι φ s k) : ∀ j : ℕ, subalgebraMvPolynomial_2 (subgroupElim_3 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then subalgebraMvPolynomial_2 (subgroupElim κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, subgroupElimIdentity]
    split_ifs with h
    · rw [addIdentity_123, rangeIdentity_54 x j]; omega
    · rw [rangeIdentity_54 x j]; omega

theorem cardLePow (h11Impl : ConstantSizeCIntermediateField) (hk : 1 ≤ k) (hs : s ≤ k) (hι : Fintype.card ι ≤ k) (hφ : Fintype.card φ ≤ k)
    (hnk : n ≤ k) (x : CardZModCondition ι φ s k) : ((List.finRange s).map fun i => subalgebraMvPolynomial_2 (subgroupElim κ n x i)).sum ≤ constantSizeC k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, subalgebraMvPolynomial_2 (subgroupElim κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then subalgebraMvPolynomial_2 (subgroupElim κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then subalgebraMvPolynomial_2 (subgroupElim κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := rangeIdentity_54 (κ := κ) (n := n) x s
  have h3 := cardBound_103 (κ := κ) (n := n) hφ x s
  have hB := ((h11Impl k s hk hs).2.2.2.2.1 (Fintype.card ι) n hι hnk).2.2
  have h4 : (k + 2) ^ s ≤ (k + 2) ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (traceEnd ι n s k + 1) ^ Fintype.card ι ≤ (gBImpl (Fintype.card ι) n k s + 2) ^ k :=
    (Nat.pow_le_pow_left (by unfold traceEnd; omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have h6Impl : (k + 2) ^ s * ((1 + (traceEnd ι n s k + 1) ^ Fintype.card ι) + 4) ≤
      (k + 2) ^ (2 * k + 2) * ((gBImpl (Fintype.card ι) n k s + 2) ^ k + 8) :=
    Nat.mul_le_mul h4 (by omega)
  omega

section valuationLtOne
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ constantSizeC k) (hR3 : 3 ≤ constantSizeC k)
include hk hR

theorem elimTraceEnd_8 : (natAddZeta κ n : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k)))).ForAllDataInProof (TwoFamGenSymData ι κ φ s (traceEnd ι n s k) k) :=
  ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_3⟩, valueNonneg_66 hk, by nlinarith [oneBound_35 (s := s) hk]⟩, inlMemElim _⟩

theorem elimTraceEnd_7 (i : Fin s) :
    (singleIdentityLeD κ n i : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k)))).ForAllDataInProof (TwoFamGenSymData ι κ φ s (traceEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  unfold singleIdentityLeD
  refine forAllData (q := TwoFamGenSymData ι κ φ s (traceEnd ι n s k) k) _ ?_ _ ?_
  · exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩

include hs hR3 in
theorem inlForAllData (x : CardZModCondition ι φ s k) (i : Fin s) (P : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))))
    (hP : P.ForAllDataInProof (TwoFamGenSymData ι κ φ s (traceEnd ι n s k) k)) :
    ((subgroupElim_4 κ n x i P).K (.inl ())).ForAllDataInProof (TwoFamGenSymData ι κ φ s (traceEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  have hg := powNonneg_4 hk x i
  apply forAllData_4
  · refine ⟨(iffIffSubalgebra _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, subalgebraInProof_56 _ _ _⟩
    · show subgroupInProof_25 κ x i l ≤ 1
      unfold subgroupInProof_25
      split_ifs
      exacts [subgroupLeOne hR3 x l, zero_le_one]
    · show 1 / 2 ≤ subgroupInProof_25 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold subgroupInProof_25
      rw [if_pos (inrMembership_2 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact valueNonneg_98 hk _ hg.1
    · exact (powBoundInProof_207 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := inrIdentity_6 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, elimTraceEnd_7 hk hR i⟩, elimTraceEnd_8 hk hR⟩
    · have hG := kBound_2 (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inlMemElim _⟩
      · show 0 ≤ f.g + intermediateFieldInProof_2 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + intermediateFieldInProof_2 k s ≤ _
        rw [hgf]
        nlinarith

include hs hR3 in
theorem forAllDataTraceEnd (x : CardZModCondition ι φ s k) : ∀ j : ℕ, (subgroupElim_3 κ n x j).ForAllDataInProof (TwoFamGenSymData ι κ φ s (traceEnd ι n s k) k)
  | 0 => elimTraceEnd_8 hk hR
  | j + 1 => by
    rw [subgroupElimIdentity]
    split_ifs with h
    · exact (forAllDataIff _ _ _).2 ⟨forAllDataTraceEnd x j, inlForAllData hk hs hR hR3 x ⟨j, h⟩ _ (forAllDataTraceEnd x j)⟩
    · exact forAllDataTraceEnd x j
end valuationLtOne

end subgroupElim_2

end LengthFilterLeOfFnEqMapTheory

theorem constantSizeCInProof_2 (h11Impl : ConstantSizeCIntermediateField) : CardSubgroupElimCondition := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs
  have hk : 1 ≤ k := by omega
  have hE := (h11Impl k s hk hs).2.2.2.2.2.1
  have hR : k ^ 2 + 2 * k + 2 ≤ constantSizeC k := by nlinarith
  have hR3 : 3 ≤ constantSizeC k := by nlinarith
  have sqrtCard_3 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ constantSizeC k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ constantSizeC k by omega), (show 0 < constantSizeC k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (subgroupInProof ι κ φ s) ≤ constantSizeC k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < subgroupInProof_11 ι κ φ n s l ∧ subgroupInProof_11 ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((constantSizeC k : ℕ) : ℝ) ≤ (subgroupInProof_14 x l : ℝ) ∧ (subgroupInProof_14 x l : ℝ) ≤ 2 - 1 / ((constantSizeC k : ℕ) : ℝ)
    have h := LengthFilterLeOfFnEqMapTheory.oneIdentitySubBoundLe hR3 x l
    have hR0Impl : (1 : ℝ) ≤ constantSizeC k := by exact_mod_cast (show 1 ≤ constantSizeC k by omega)
    have : 1 / ((constantSizeC k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hR0Impl
    exact ⟨h.1, by linarith [h.2]⟩
  · exact LengthFilterLeOfFnEqMapTheory.inlMemElim _
  · show (((List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).map
      fun r => subalgebraMvPolynomial_2 (r.K (Sum.inl ()))).sum ≤ constantSizeC k
    rw [List.map_map]
    exact LengthFilterLeOfFnEqMapTheory.cardLePow h11Impl hk hs hι hφ hnk x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, LengthFilterLeOfFnEqMapTheory.inlForAllData hk hs sqrtCard_3 hR3 x i _ (LengthFilterLeOfFnEqMapTheory.forAllDataTraceEnd hk hs sqrtCard_3 hR3 x i), ?_⟩
    · show IhCases.SubringLamCondition (constantSizeC k) (IhCases.t (Sum.inr (Sum.inl i) : elimInProof_6 ι s (traceEnd ι n s k)) (subgroupInProof_10 κ i) (intermediateFieldInProof_2 k s))
      exact (LengthFilterLeOfFnEqMapTheory.atomForAllData _ _ _ _).2 ⟨⟨_, LengthFilterLeOfFnEqMapTheory.inrMembership_2 i⟩, LengthFilterLeOfFnEqMapTheory.valueNonneg_66 hk,
        by nlinarith [LengthFilterLeOfFnEqMapTheory.oneBound_35 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := LengthFilterLeOfFnEqMapTheory.inrIdentity_6 x i _ hf
      refine ⟨?_, ?_⟩
      · show subgroupInProof_11 ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end Arithmetic.ConstantTuple
