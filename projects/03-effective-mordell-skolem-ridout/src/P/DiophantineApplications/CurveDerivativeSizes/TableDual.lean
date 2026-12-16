module
public import P.DiophantineApplications.CurveDerivativeSizes.Coeff
public import P.DiophantineApplications.FunctionSizeBounds.StalkClosedPointTo

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField AbcStatement Finset
open NatDegreeProdLeTotalWeightEqTheory
namespace NatDegreeProdLeTotalWeightEqTheory

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem addLeG_2 {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : SizedImpl 𝓑 P₀ y g H) : 𝓑.m + 1 ≤ g := by
  have h1 := hS.model.natDegree_eq
  have h2 : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω]
    simp
  have h3 := hS.degree.1
  omega

theorem hNonneg {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : SizedImpl 𝓑 P₀ y g H) : 0 ≤ H :=
  (valueNonneg_2 _).trans (hS.table 0 0 0 0)

theorem valueIdentity_24 (O : pointsImpl F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valueImpl O (f * g) = valueImpl O f * valueImpl O g := by
  obtain ⟨φ, hφ, -⟩ := (stalkClosedPointToInProof F K).1 O
  have h := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at h
  exact h

theorem valueIdentity_64 (O : pointsImpl F K) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    valueImpl O (f ^ n) = valueImpl O f ^ n := by
  obtain ⟨φ, hφ, -⟩ := (stalkClosedPointToInProof F K).1 O
  have h := map_pow φ ⟨f, hf⟩ n
  rw [hφ, hφ] at h
  exact h

theorem valueLeAdd {𝓑 : MatrixIsSymmHermiteHermiteData F K} {y : K} {H : ℝ} {O : pointsImpl F K}
    (hO : MvPolynomialLenData 𝓑 y H O) (a : 𝓑.CardCarrier) : ht (valueImpl O (𝓑.s a)) ≤ (a.2 + 1 : ℕ) * H := by
  obtain ⟨htm, intermediateFieldAdjoin_53⟩ := hO.2.2 𝓑.t (Or.inl rfl)
  obtain ⟨hdm, hDenLeH⟩ := hO.2.2 (𝓑.dual a.1) (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))
  have hpmImpl : 𝓑.t ^ (a.2 : ℕ) ∈ O.1 := pow_mem htm _
  unfold MatrixIsSymmHermiteHermiteData.s
  rw [valueIdentity_24 O hpmImpl hdm, valueIdentity_64 O htm]
  refine (mulLeAdd_2 _ _).trans ?_
  rw [powEqMul_3]
  push_cast
  nlinarith [valueNonneg_2 (valueImpl O 𝓑.t)]

theorem logIdentity_37 (e : ℕ) : ht (e : F) = Real.log e := by
  have h := natAbsBound (F := F) (e : ℤ)
  simp only [Int.cast_natCast, Nat.abs_cast] at h
  rw [h]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · rw [max_eq_left (by exact_mod_cast he)]

theorem sumLeLog_27 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp only [div_mul_cancel₀ _ hd.ne']
  linarith

theorem tableLeLog {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : SizedImpl 𝓑 P₀ y g H) (l l' a : Fin (𝓑.m + 1)) (e : ℕ) :
    ht ((𝓑.table l l' a).eval (e : F)) ≤
      (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) := by
  set p := 𝓑.table l l' a with hp
  have hdegImpl : p.natDegree < 2 * g + 1 := by
    by_cases h0 : p = 0
    · rw [h0]; simp
    · have hle : p.natDegree + 𝓑.d a ≤ 𝓑.d l + 𝓑.d l' := 𝓑.hTableLeAdd l l' a h0
      have := hS.cardBound_5 l
      have := hS.cardBound_5 l'
      omega
  rw [eval_eq_sum_range' hdegImpl]
  refine (sumLeLog_27 _ _).trans ?_
  have htermImpl : ∀ i ∈ Finset.range (2 * g + 1),
      ht (p.coeff i * (e : F) ^ i) ≤ H + i * Real.log e := by
    intro i _
    refine (mulLeAdd_2 _ _).trans ?_
    rw [powEqMul_3, logIdentity_37]
    have := hS.table l l' a i
    rw [← hp] at this
    linarith
  have hsum := Finset.sum_le_sum htermImpl
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul] at hsum
  have hidImpl : (∑ i ∈ Finset.range (2 * g + 1), (i : ℝ)) = g * (2 * g + 1) := by
    have h := Finset.sum_range_id_mul_two (2 * g + 1)
    have h' : (∑ i ∈ Finset.range (2 * g + 1), i) = g * (2 * g + 1) := by
      have : (2 * g + 1 - 1) = 2 * g := by omega
      rw [this] at h
      nlinarith
    have h'' := congrArg (Nat.cast : ℕ → ℝ) h'
    push_cast at h''
    exact h''
  rw [hidImpl, nsmul_eq_mul] at hsum
  simp only [Finset.card_range]
  push_cast at hsum ⊢
  linarith

theorem cardEqZero {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₀ : F[X][X]} {y : K} {H : ℝ}
    (hS : SizedImpl 𝓑 P₀ y 1 H) : Fintype.card 𝓑.CardCarrier = 0 := by
  have hm : 𝓑.m = 0 := by have := addLeG_2 hS; omega
  rw [Fintype.card_sigma]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : l = 0 := Fin.ext (by have := l.isLt; simp; omega)
  subst hl
  simp [𝓑.d_zero]

theorem logBound_441 {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.CardCarrier → pointsImpl F K} (hS : SizedImpl 𝓑 P₀ y g H) (hq : ∀ j, MvPolynomialLenData 𝓑 y H (q j))
    (a j : 𝓑.CardCarrier) : ht (matrixCardCarrier 𝓑 q a j) ≤ 2 * (g ^ 3 * H + g * Real.log (g + 1)) := by
  have hH := hNonneg hS
  have hn : Fintype.card 𝓑.CardCarrier ≤ g := hS.card_le
  have hnr : (Fintype.card 𝓑.CardCarrier : ℝ) ≤ g := by exact_mod_cast hn
  unfold matrixCardCarrier
  refine (cardBound_174 _ a j).trans ?_
  have hNormLeX : ∀ i b : 𝓑.CardCarrier,
      ht ((Matrix.of fun j b => valueImpl (q j) (𝓑.s b)) i b) ≤ g * H := by
    intro i b
    simp only [Matrix.of_apply]
    refine (valueLeAdd (hq i) b).trans ?_
    have hb : (b.2 : ℕ) + 1 ≤ g := by
      have := b.2.isLt
      have := hS.cardBound_5 b.1
      omega
    have hb' : (((b.2 : ℕ) + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hb
    exact mul_le_mul_of_nonneg_right hb' hH
  have hsum : ∑ i : 𝓑.CardCarrier, ∑ b : 𝓑.CardCarrier,
      ht ((Matrix.of fun j b => valueImpl (q j) (𝓑.s b)) i b) ≤
        (Fintype.card 𝓑.CardCarrier : ℝ) * ((Fintype.card 𝓑.CardCarrier : ℝ) * (g * H)) := by
    calc _ ≤ ∑ i : 𝓑.CardCarrier, ∑ b : 𝓑.CardCarrier, (g : ℝ) * H :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => hNormLeX i b
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have hMulEqMulNonneg : (0 : ℝ) ≤ g * H := mul_nonneg (Nat.cast_nonneg _) hH
  have h1 : (Fintype.card 𝓑.CardCarrier : ℝ) * ((Fintype.card 𝓑.CardCarrier : ℝ) * (g * H)) ≤ g ^ 3 * H := by
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝓑.CardCarrier := Nat.cast_nonneg _
    calc _ ≤ (g : ℝ) * ((g : ℝ) * (g * H)) := by gcongr
      _ = _ := by ring
  have differentiableOnEqExp : Real.log ((Fintype.card 𝓑.CardCarrier + 1 : ℕ) : ℝ) ≤ Real.log (g + 1) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have hLogNonneg : 0 ≤ Real.log ((Fintype.card 𝓑.CardCarrier + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg (Fintype.card 𝓑.CardCarrier) : (0 : ℝ) ≤ _)])
  have h2 : (Fintype.card 𝓑.CardCarrier : ℝ) * Real.log ((Fintype.card 𝓑.CardCarrier + 1 : ℕ) : ℝ) ≤
      g * Real.log (g + 1) := by
    gcongr
  linarith

def logInProof_46 (g : ℕ) (H : ℝ) : ℝ :=
  (2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1) * H + (2 * g ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2)

theorem valueIdentity_55 (O : pointsImpl F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valueImpl O (f * g) = valueImpl O f * valueImpl O g := by
  obtain ⟨φ, hφ, -, -⟩ := (stalkClosedPointToInProof F K).1 O
  have h1 := hφ ⟨f * g, mul_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f * g, mul_mem hf hg⟩ = φ ⟨f, hf⟩ * φ ⟨g, hg⟩ := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem valueIdentity_41 (O : pointsImpl F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valueImpl O (f + g) = valueImpl O f + valueImpl O g := by
  obtain ⟨φ, hφ, -, -⟩ := (stalkClosedPointToInProof F K).1 O
  have h1 := hφ ⟨f + g, add_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f + g, add_mem hf hg⟩ = φ ⟨f, hf⟩ + φ ⟨g, hg⟩ := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem valueIdentity_54 (O : pointsImpl F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valueImpl O (f - g) = valueImpl O f - valueImpl O g := by
  obtain ⟨φ, hφ, -, -⟩ := (stalkClosedPointToInProof F K).1 O
  have h1 := hφ ⟨f - g, sub_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f - g, sub_mem hf hg⟩ = φ ⟨f, hf⟩ - φ ⟨g, hg⟩ := map_sub φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem valueEqC_2 (O : pointsImpl F K) (c : F) : valueImpl O (algebraMap F K c) = c :=
  ((stalkClosedPointToInProof F K).1 O).choose_spec.2.1 c

theorem valueIdentity_59 (O : pointsImpl F K) {ι : Type} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ O.1) : valueImpl O (∑ i ∈ s, x i) = ∑ i ∈ s, valueImpl O (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueEqC_2 O 0
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ O.1 := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      valueIdentity_41 O (hx i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem prodLeSum_15 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_prod_le s x
  simp only [ht]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right h hd.le

theorem logBound_426 {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.CardCarrier → pointsImpl F K} (hS : SizedImpl 𝓑 P₀ y g H) (hq : ∀ j, MvPolynomialLenData 𝓑 y H (q j))
    (hN : ConstAlgebraMapClosedNData 𝓑 q) {c : F} (hc : DualCardCondition 𝓑 q c) : ht c ≤ logInProof_46 g H := by
  have hm := addLeG_2 hS
  have hH := hNonneg hS
  have hg1 : 1 ≤ g := by omega
  have hMulBound_24 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hMultiplicityEqBy : ((𝓑.m : ℝ) + 1) ≤ g := by exact_mod_cast hm
  have hn : Fintype.card 𝓑.CardCarrier ≤ g := hS.card_le
  set L := Real.log (2 * g + 2) with hL
  have hL0Impl : 0 ≤ L := Real.log_nonneg (by linarith)
  have differentiableOnEqExp : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * g + 2 → Real.log x ≤ L := by
    intro x hx0 hx
    rcases hx0.eq_or_lt with rfl | hx0
    · simpa using hL0Impl
    · exact Real.log_le_log hx0 hx
  have hLogIdentity_247 : ∀ e : ℕ, e ≤ g → Real.log e ≤ L := fun e he =>
    differentiableOnEqExp e (Nat.cast_nonneg e) (by have : (e : ℝ) ≤ g := by exact_mod_cast he
                                                    linarith)
  have hLogIdentity_3 : Real.log 2 ≤ L := differentiableOnEqExp 2 (by norm_num) (by linarith)
  have hnatImpl : ∀ e : ℕ, e ≤ g → ht ((e : ℕ) : F) ≤ L := by
    intro e he
    have h := natAbsBound (F := F) (e : ℤ)
    rw [Int.cast_natCast] at h
    rw [h]
    apply differentiableOnEqExp _ (le_trans zero_le_one (le_max_right _ _))
    have : (e : ℝ) ≤ g := by exact_mod_cast he
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact max_le (by linarith) (by linarith)
  have cardLeOfAddLeRight : ∀ j, ht (valueImpl (q j) 𝓑.t) ≤ H := fun j => ((hq j).2.2 𝓑.t (Or.inl rfl)).2
  have hdiff : ∀ (j : 𝓑.CardCarrier) (e : ℕ), e ≤ g → ht ((e : F) - valueImpl (q j) 𝓑.t) ≤ 2 * L + H := by
    intro j e he
    have h1 := subLeLog ((e : F)) (valueImpl (q j) 𝓑.t)
    have h3 := hnatImpl e he
    have h2 := cardLeOfAddLeRight j
    linarith
  have hfin : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α ≤ 2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1 →
      β ≤ 2 * g ^ 3 + g ^ 2 + 2 * g + 3 → α * H + β * L ≤ logInProof_46 g H := by
    intro α β _ _ hα hβ
    unfold logInProof_46
    exact add_le_add (mul_le_mul_of_nonneg_right hα hH) (mul_le_mul_of_nonneg_right hβ hL0Impl)
  have hg2 : (0 : ℝ) ≤ g ^ 2 := by positivity
  have hg3 : (1 : ℝ) ≤ g ^ 3 := one_le_pow₀ hMulBound_24
  rcases hc with ⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, (⟨j, rfl⟩ | rfl | rfl)⟩
  · rcases hf with rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩
    · refine (cardLeOfAddLeRight j).trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.ω l) (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine (valueLeAdd (hq j) a).trans ?_
      have ha : a.2.1 + 1 ≤ g := by
        have h1 := a.2.isLt
        have h2 := hS.cardBound_5 a.1
        omega
      have haR : ((a.2.1 + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast ha
      have := hfin ((a.2.1 + 1 : ℕ) : ℝ) 0 (Nat.cast_nonneg _) le_rfl (by nlinarith) (by nlinarith)
      linarith
    · have heImpl : e ≤ g := he.trans hn
      by_cases hmem : dualAlgebraMap 𝓑 e a b ∈ (q j).1
      · have hOMembership_3 : 𝓑.t ∈ (q j).1 := ((hq j).2.2 _ (Or.inl rfl)).1
        have hDualEqBy : ∀ l, 𝓑.dual l ∈ (q j).1 := fun l =>
          ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
        have hAlgebraMapIdentity_184 : ∀ c : F, algebraMap F K c ∈ (q j).1 := (q j).2.1
        have hUMemO : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem (hAlgebraMapIdentity_184 _) hOMembership_3
        have hvu : valueImpl (q j) (algebraMap F K (e : F) - 𝓑.t) = (e : F) - valueImpl (q j) 𝓑.t := by
          rw [valueIdentity_54 _ (hAlgebraMapIdentity_184 _) hOMembership_3, valueEqC_2]
        have hValueDistinct : valueImpl (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
          rw [hvu, sub_ne_zero]
          exact (hN.2.1 j e he).symm
        have hu0 : algebraMap F K (e : F) - 𝓑.t ≠ 0 := by
          intro h
          apply hValueDistinct
          rw [h]
          simpa using valueEqC_2 (q j) 0
        have hnum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            dualAlgebraMap 𝓑 e a b * (algebraMap F K (e : F) - 𝓑.t) := by
          unfold dualAlgebraMap
          rw [div_mul_cancel₀ _ hu0]
        have hValueIdentity_11 : valueImpl (q j) (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            ∑ l, valueImpl (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F) := by
          rw [valueIdentity_59 _ _ _ (fun l _ => mul_mem (hDualEqBy l) (hAlgebraMapIdentity_184 _))]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [valueIdentity_55 _ (hDualEqBy l) (hAlgebraMapIdentity_184 _), valueEqC_2]
        have hvalImpl : valueImpl (q j) (dualAlgebraMap 𝓑 e a b) =
            (∑ l, valueImpl (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) /
              ((e : F) - valueImpl (q j) 𝓑.t) := by
          rw [← hvu, eq_div_iff hValueDistinct, ← valueIdentity_55 _ hmem hUMemO, ← hnum, hValueIdentity_11]
        rw [hvalImpl]
        refine (logBound_11 _ _).trans ?_
        have hsum := sumLeLog_27 (Finset.univ : Finset (Fin (𝓑.m + 1)))
          (fun l => valueImpl (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F))
        have htermImpl : ∀ l : Fin (𝓑.m + 1), ht (valueImpl (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by
          intro l
          refine (mulLeAdd_2 _ _).trans ?_
          have h1 := ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2
          have h2 := tableLeLog hS l b a e
          have h3 := hLogIdentity_247 e heImpl
          have h4 : Real.log (2 * g + 1) ≤ L := differentiableOnEqExp _ (by positivity) (by linarith)
          have h5 : g * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
            apply mul_le_mul_of_nonneg_left h3; positivity
          linarith
        have hsum2 : ∑ l : Fin (𝓑.m + 1), ht (valueImpl (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            (𝓑.m + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) := by
          refine (Finset.sum_le_sum fun l _ => htermImpl l).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          exact le_rfl
        have hcard : Real.log ((Finset.univ : Finset (Fin (𝓑.m + 1))).card) ≤ L := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact differentiableOnEqExp _ (by positivity) (by push_cast; linarith)
        have hd := hdiff j e heImpl
        have hinner : 0 ≤ H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by positivity
        have hmul : ((𝓑.m : ℝ) + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) ≤
            g * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) :=
          mul_le_mul_of_nonneg_right hMultiplicityEqBy hinner
        have := hfin (2 * g ^ 2 + 2 * g + 1) (2 * g ^ 3 + g ^ 2 + g + 3) (by positivity)
          (by positivity) (by nlinarith) (by nlinarith)
        nlinarith
      · have h0 : valueImpl (q j) (dualAlgebraMap 𝓑 e a b) = 0 := by
          simp [valueImpl, hmem]
        rw [h0, valueEqZero_19]
        have := hfin 0 0 le_rfl le_rfl (by nlinarith) (by nlinarith)
        linarith
  · refine (logBound_441 hS hq a j).trans ?_
    have h1 : Real.log (g + 1) ≤ L := differentiableOnEqExp _ (by positivity) (by linarith)
    have h2 : (g : ℝ) * Real.log (g + 1) ≤ g * L := mul_le_mul_of_nonneg_left h1 (by positivity)
    have := hfin (2 * g ^ 3) (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [unfoldLogHeightEq]
    refine (hdiff j e (he.trans hn)).trans ?_
    have := hfin 1 2 zero_le_one zero_le_two (by nlinarith) (by nlinarith)
    linarith
  · refine (prodLeSum_15 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.CardCarrier : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [unfoldLogHeightEq]
    refine (prodLeSum_15 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.CardCarrier : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith

end Values

end NatDegreeProdLeTotalWeightEqTheory
end Corollaries.Curves
