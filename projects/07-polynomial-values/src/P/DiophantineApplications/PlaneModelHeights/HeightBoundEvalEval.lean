module
public import P.DiophantineApplications.PowerSeriesAtPoints.Base

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField AbcStatement

namespace CenterInvariantCondition

theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

theorem heightNonneg {F : Type} [Field F] [NumberField F] (G : F[X][X]) : 0 ≤ height G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_2 _

theorem coeffLeNatDegree {F : Type} [Field F] [NumberField F] (G : F[X][X]) {i j : ℕ}
    (hx : (G.coeff i).coeff j ≠ 0) : ht ((G.coeff i).coeff j) ≤ height G := by
  have hi : i ∈ G.support := mem_support_iff.2 fun h => hx (by rw [h, coeff_zero])
  have hj : j ∈ (G.coeff i).support := mem_support_iff.2 hx
  calc ht ((G.coeff i).coeff j) ≤ ∑ j ∈ (G.coeff i).support, ht ((G.coeff i).coeff j) :=
        Finset.single_le_sum (f := fun j => ht ((G.coeff i).coeff j)) (fun _ _ => valueNonneg_2 _) hj
    _ ≤ height G := Finset.single_le_sum (f := fun i => ∑ j ∈ (G.coeff i).support, ht ((G.coeff i).coeff j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_2 _) hi

theorem heightIdentity_12 {F₀ F : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F)
    (hf : ∀ x, ht (f x) = ht x) (G : F₀[X][X]) : height (G.map (mapRingHom f)) = height G := by
  have hinj : Function.Injective (mapRingHom f) := Polynomial.map_injective f f.injective
  unfold height
  rw [support_map_of_injective G hinj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_map, coe_mapRingHom, support_map_of_injective _ f.injective]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_map, hf]

theorem degreeLeIff {A B : Type} [Field A] [Field B] (f : A →+* B) (G : A[X][X]) (m : ℕ) :
    DegreeLe (G.map (mapRingHom f)) m ↔ DegreeLe G m := by
  have hinj : Function.Injective (mapRingHom f) := Polynomial.map_injective f f.injective
  unfold DegreeLe
  rw [natDegree_map_eq_of_injective hinj]
  simp only [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective f.injective]

theorem polynomialEqEval_5 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : A[X][X]) (a b : A) :
    (G.map (mapRingHom f)).evalEval (f a) (f b) = f (G.evalEval a b) := by
  have h2 : (G.map (mapRingHom f)).eval (C (f b)) = mapRingHom f (G.eval (C b)) := by
    rw [eval_map, eval, hom_eval₂]
    simp
  rw [evalEval, h2, coe_mapRingHom, eval_map, eval₂_at_apply]

theorem existsBaseChangeToAffine {F : Type} [Field F] [NumberField F] (E : IntermediateField ℚ F) (G : F[X][X])
    (hG : ∀ i j, (G.coeff i).coeff j ∈ E) : ∃ G₁ : E[X][X], G₁.map (mapRingHom (algebraMap E F)) = G := by
  have hG' : G ∈ lifts (mapRingHom (algebraMap E F)) := by
    refine (lifts_iff_coeff_lifts G).2 fun i => ?_
    obtain ⟨q, hq⟩ := (mem_lifts (f := algebraMap E F) _).1
      ((lifts_iff_coeff_lifts (G.coeff i)).2 fun j => ⟨⟨_, hG i j⟩, rfl⟩)
    exact ⟨q, hq⟩
  exact (mem_lifts G).1 hG'

theorem intermediateFieldEqTop_7 {F : Type} [Field F] [NumberField F] (S : Set F) :
    adjoin ℚ (((↑) : adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  rw [← lift_inj, lift_adjoin, lift_top, Set.image_preimage_eq_of_subset]
  intro x hx
  exact ⟨⟨x, subset_adjoin ℚ S hx⟩, rfl⟩

theorem heightBound_15 {n : ℕ → ℕ} (hM : NormedAddCommGroupInnerProduct_3 n) {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {g : ℕ} (hK : IsCurveFunctionField F K) (hg : functionFieldGenus F K = g) (h2 : 2 ≤ g) :
    ∃ (G₀ : F[X][X]) (t y : K), IsModel G₀ t y ∧ DegreeLe G₀ (n g) ∧
      ∀ (G : F[X][X]) (t' y' : K), IsModel G t' y' → DegreeLe G (n g) → height G₀ ≤ height G + 1 := by
  set S : Set ℝ := {r | ∃ (G : F[X][X]) (t y : K), IsModel G t y ∧ DegreeLe G (n g) ∧ height G = r}
  obtain ⟨G, t, y, monicInProof_33, differentiableAtInProof_33⟩ := hM F K hK (by rw [hg]; exact h2)
  rw [hg] at differentiableAtInProof_33
  have hNeInProof : S.Nonempty := ⟨_, G, t, y, monicInProof_33, differentiableAtInProof_33, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨G, t, y, -, -, rfl⟩; exact heightNonneg G⟩
  obtain ⟨_, ⟨G₀, t₀, y₀, hm, hd, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hNeInProof (lt_add_one (sInf S))
  refine ⟨G₀, t₀, y₀, hm, hd, fun G t' y' hG hArg_2 => ?_⟩
  have := csInf_le hbdd ⟨G, t', y', hG, hArg_2, rfl⟩
  linarith

theorem addBound_661 {a η₁ η₂ α β₁ β₂ K₁ K₂ h σ X₁ X₂ : ℝ} (ha : 0 ≤ a) (hη₁ : 4 * η₁ * α = 1) (hValueNonneg_166 : 0 ≤ η₁)
    (hη₂ : (1 + a) * η₂ = η₁) (hX₁ : X₁ ≤ α * (1 + (h + σ)) + β₁) (hX₂ : X₂ ≤ α * (1 + (h + σ)) + β₂)
    (hh : h ≤ η₂ * X₂ + K₂) (hσ : σ ≤ a * h + η₁ * X₁ + K₁) :
    h + σ ≤ 1 + 2 * (η₁ * (β₁ + β₂) + (1 + a) * K₂ + K₁) := by
  have e1 : (1 + a) * h ≤ (1 + a) * (η₂ * X₂ + K₂) := mul_le_mul_of_nonneg_left hh (by linarith)
  have e2 : η₁ * X₁ ≤ η₁ * (α * (1 + (h + σ)) + β₁) := mul_le_mul_of_nonneg_left hX₁ hValueNonneg_166
  have e3Impl : η₁ * X₂ ≤ η₁ * (α * (1 + (h + σ)) + β₂) := mul_le_mul_of_nonneg_left hX₂ hValueNonneg_166
  have e4 : (1 + a) * (η₂ * X₂ + K₂) = η₁ * X₂ + (1 + a) * K₂ := by
    rw [mul_add, ← mul_assoc, hη₂]
  have e5 : η₁ * (α * (1 + (h + σ)) + β₁) + η₁ * (α * (1 + (h + σ)) + β₂) =
      (1 + (h + σ)) / 2 + η₁ * (β₁ + β₂) := by
    linear_combination ((1 + (h + σ)) / 2) * hη₁
  linarith

theorem encardLeCard_2 {ι α : Type} (s : Finset ι) (A : ι → Set α) :
    (⋃ i ∈ s, A i).encard ≤ ∑ i ∈ s, (A i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

theorem encardLeB_4 {F : Type} {SubMatrixRelEqCases : Set (F × F)} {B : ℕ}
    (h : ∀ P ⊆ SubMatrixRelEqCases, P.Finite → (Prod.fst '' P).encard ≤ B) : (Prod.fst '' SubMatrixRelEqCases).encard ≤ B := by
  by_contra hlt
  have hk : ((B + 1 : ℕ) : ℕ∞) ≤ (Prod.fst '' SubMatrixRelEqCases).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨X, hX, hXc⟩ := Set.exists_subset_encard_eq hk
  have hFDivisibility : X.Finite := Set.finite_of_encard_eq_coe hXc
  obtain ⟨P, errInProof_14, hPf, hdimLe_2⟩ := Set.exists_subset_image_finite_and.1 ⟨X, hX, hFDivisibility, rfl⟩
  have := h P errInProof_14 hPf
  rw [← hdimLe_2, hXc] at this
  norm_cast at this
  omega

variable {n : ℕ → ℕ}

theorem heightLeB (hF : NumberFieldFinrankCondition_20) (hL : ∀ d, toAffinePoint_2 {d} fun C L => L + C)
    (hK : ∀ d, CenterInvariant n {d} fun C L => L + C) {g : ℕ} (hg : 2 ≤ g) (k : ℕ) :
    ∃ B : ℕ, ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
      (S : Set F) (σ : ℝ) (Q : Set (F × F)), IsCurveFunctionField F K → functionFieldGenus F K = g → IsModel G₀ t y →
      DegreeLe G₀ (n g) →
      (∀ (G : F[X][X]) (t' y' : K), IsModel G t' y' → DegreeLe G (n g) → height G₀ ≤ height G + 1) →
      finrank ℚ (adjoin ℚ S) = k → 0 ≤ σ → (∀ x ∈ S, ht x ≤ height G₀ + σ) →
      (∀ i j, (G₀.coeff i).coeff j ∈ adjoin ℚ S) →
      (∀ p ∈ Q, p.1 ∈ adjoin ℚ S ∧ p.2 ∈ adjoin ℚ S ∧ G₀.evalEval p.1 p.2 = 0 ∧ σ ≤ ht p.1 + ht p.2) →
      (Prod.fst '' Q).encard ≤ B := by
  obtain ⟨c, hc⟩ := hF.1 k
  obtain ⟨commuteInProof_2, C₁, hL'⟩ := hL k (n g)
  obtain ⟨C, hC⟩ := hL' k (Set.mem_singleton k)
  set a := |C₁|
  set c' := |c|
  set α := (a + 1) * (c' + 1)
  have ha : 0 ≤ a := abs_nonneg _
  have hc' : 0 ≤ c' := abs_nonneg _
  have hα : 0 < α := by positivity
  set η₁ : ℝ := 1 / (4 * α) with minInProof_26
  have hSmall_4 : 0 < η₁ := by positivity
  have hη₁ : 4 * η₁ * α = 1 := by
    rw [minInProof_26]
    field_simp
  obtain ⟨mvPolynomialSubring_2, N₁, hK₁⟩ := hK k g hg η₁ hSmall_4
  obtain ⟨hMemSingleton_2, hC₁⟩ := hK₁ k (Set.mem_singleton k)
  set a' := |mvPolynomialSubring_2|
  have ha' : 0 ≤ a' := abs_nonneg _
  set η₂ : ℝ := η₁ / (1 + a') with smallInProof_10
  have hSmall_6 : 0 < η₂ := by positivity
  have hη₂ : (1 + a') * η₂ = η₁ := by
    rw [smallInProof_10]
    field_simp
  obtain ⟨_, N₂, hK₂⟩ := hK k g hg η₂ hSmall_6
  obtain ⟨hMemSingleton, hC₂⟩ := hK₂ k (Set.mem_singleton k)
  set SubfieldAlgebraicIndependent_2 := max N₁ N₂
  set M := 1 + 2 * (η₁ * ((a * |C| + |hMemSingleton_2|) + (a * |C| + |hMemSingleton|)) + (1 + a') * (|hMemSingleton| + 1) + |hMemSingleton_2|)
  set Λ := a * (1 + M + (c' * (1 + M) + |C|))
  obtain ⟨B, hB⟩ := hF.2.1 k Λ
  refine ⟨commuteInProof_2 + (SubfieldAlgebraicIndependent_2 + B), fun F K _ _ _ _ G₀ t y S σ Q hKc hGenusEqG hm hd hminImpl hS hσ commuteHcoef hcoefImpl hQ => ?_⟩
  set E := adjoin ℚ S
  set f : E →+* F := algebraMap E F
  have h3 : ∀ x : E, ht (f x) = ht x := hF.2.2 E F f
  obtain ⟨G₁, hG₁⟩ := existsBaseChangeToAffine E G₀ hcoefImpl
  have hmodImpl : IsModel (G₁.map (mapRingHom f)) t y := by rw [hG₁]; exact hm
  have hdegImpl : DegreeLe G₁ (n g) := (degreeLeIff f G₁ _).1 (by rw [hG₁]; exact hd)
  have hh₁ : height G₁ = height G₀ := by rw [← hG₁, heightIdentity_12 f h3]
  set h := height G₀
  have h0 : 0 ≤ h := heightNonneg G₀
  set L := Real.log |(discr E : ℝ)|
  have logDiscr_23 : L ≤ c * (1 + (h + σ)) :=
    hc E (((↑) : E → F) ⁻¹' S) (h + σ) hS.le (intermediateFieldEqTop_7 S) (by linarith)
      fun x hx => by rw [← h3 x]; exact commuteHcoef _ hx
  set Q₀ : Set (E × E) := {p | ((p.1 : F), (p.2 : F)) ∈ Q}
  have heval : ∀ p ∈ Q₀, G₁.evalEval p.1 p.2 = 0 := fun p hp =>
    (map_eq_zero_iff f f.injective).1 (by rw [← polynomialEqEval_5, hG₁]; exact (hQ _ hp).2.2.1)
  have algebraMapInProof_167 : ∀ p ∈ Q₀, σ ≤ ht p.1 + ht p.2 := fun p hp => by
    rw [← h3, ← h3]; exact (hQ _ hp).2.2.2
  have hAddBound_19 : Prod.fst '' Q ⊆ f '' (Prod.fst '' Q₀) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p.1, (hQ p hp).1⟩, ⟨(⟨p.1, (hQ p hp).1⟩, ⟨p.2, (hQ p hp).2.1⟩), hp, rfl⟩, rfl⟩
  have expInProof_151 := hC E F K G₁ t y hS hKc (by rw [hGenusEqG]; exact hg) hmodImpl hdegImpl
  set Λ₀ := a * (1 + h + (c' * (1 + (h + σ)) + |C|))
  have hmax : ∀ C₀ : ℝ, max 0 (L + C₀) ≤ c' * (1 + (h + σ)) + |C₀| := fun C₀ => by
    have e1 : c * (1 + (h + σ)) ≤ c' * (1 + (h + σ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
    have e2 : 0 ≤ c' * (1 + (h + σ)) := mul_nonneg hc' (by linarith)
    exact max_le (by linarith [abs_nonneg C₀]) (by linarith [le_abs_self C₀])
  have hbig : C₁ * (1 + height G₁ + max 0 (L + C)) ≤ Λ₀ := by
    rw [hh₁]
    have hClosedBallMembership : 0 ≤ 1 + h + max 0 (L + C) := by linarith [le_max_left 0 (L + C)]
    exact mul_le_mul (le_abs_self C₁) (by linarith [hmax C]) hClosedBallMembership ha
  set Small := {p ∈ Q₀ | ht p.1 + ht p.2 ≤ Λ₀}
  have hsplit : Prod.fst '' Q₀ ⊆ Prod.fst '' {p : E × E | G₁.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + height G₁ + max 0 (L + C)) < ht p.1 + ht p.2} ∪ Prod.fst '' Small := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hs : ht p.1 + ht p.2 ≤ Λ₀
    · exact Or.inr ⟨p, ⟨hp, hs⟩, rfl⟩
    · exact Or.inl ⟨p, ⟨heval p hp, lt_of_le_of_lt hbig (not_le.mp hs)⟩, rfl⟩
  have finsuppSingle_53 : (Prod.fst '' Small).encard ≤ ((SubfieldAlgebraicIndependent_2 + B : ℕ) : ℕ∞) := by
    by_cases hN : (SubfieldAlgebraicIndependent_2 : ℕ∞) < (Prod.fst '' Small).encard
    · have hValueNonneg_23 : 0 ≤ Λ₀ := mul_nonneg ha (by
        have := mul_nonneg hc' (by linarith : (0 : ℝ) ≤ 1 + (h + σ))
        linarith [abs_nonneg C])
      have hN₁ : (N₁ : ℕ∞) < (Prod.fst '' Small).encard :=
        lt_of_le_of_lt (by exact_mod_cast le_max_left N₁ N₂) hN
      have hN₂ : (N₂ : ℕ∞) < (Prod.fst '' Small).encard :=
        lt_of_le_of_lt (by exact_mod_cast le_max_right N₁ N₂) hN
      have hT : ∀ p ∈ Small, G₁.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ Λ₀ + h :=
        fun p hp => ⟨heval p hp.1, by linarith [hp.2]⟩
      obtain ⟨-, p, hpT, hp⟩ := hC₁ E F K G₁ t y Small (Λ₀ + h) hS hKc hGenusEqG hmodImpl hdegImpl (by rw [hh₁]; linarith) hT hN₁
      obtain ⟨⟨G', t', y', hm', hd', hh'⟩, -⟩ := hC₂ E F K G₁ t y Small (Λ₀ + h) hS hKc hGenusEqG hmodImpl hdegImpl
        (by rw [hh₁]; linarith) hT hN₂
      set X₁ := Λ₀ + h + max 0 (L + hMemSingleton_2)
      set X₂ := Λ₀ + h + max 0 (L + hMemSingleton)
      have h1 : h ≤ height G' + 1 := by
        have := hminImpl (G'.map (mapRingHom f)) t' y' hm' ((degreeLeIff f G' _).2 hd')
        rwa [heightIdentity_12 f h3] at this
      have hHeightEqHh : height G' ≤ η₂ * X₂ + hMemSingleton := hh'
      have hp' : ht p.1 + ht p.2 ≤ mvPolynomialSubring_2 * height G₁ + η₁ * X₁ + hMemSingleton_2 := hp
      have hX : ∀ C₀ : ℝ, Λ₀ + h + max 0 (L + C₀) ≤ α * (1 + (h + σ)) + (a * |C| + |C₀|) := fun C₀ => by
        have e1 : a * (1 + h) ≤ a * (1 + (h + σ)) := mul_le_mul_of_nonneg_left (by linarith) ha
        have e2 := hmax C₀
        simp only [Λ₀, α]
        nlinarith
      have hFinrankEqBy_2 : mvPolynomialSubring_2 * h ≤ a' * h := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      have housePhase : h + σ ≤ M := addBound_661 ha' hη₁ hSmall_4.le hη₂ (hX hMemSingleton_2) (hX hMemSingleton)
        (by linarith [le_abs_self hMemSingleton]) (by rw [hh₁] at hp'; linarith [algebraMapInProof_167 p hpT.1, le_abs_self hMemSingleton_2])
      have hΛ : Λ₀ ≤ Λ := by
        have e1 : c' * (1 + (h + σ)) ≤ c' * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hc'
        exact mul_le_mul_of_nonneg_left (by linarith) ha
      have hsub : Prod.fst '' Small ⊆ {x : E | ht x ≤ Λ} := by
        rintro _ ⟨q, hq, rfl⟩
        show ht q.1 ≤ Λ
        linarith [hq.2, valueNonneg_2 q.2]
      refine (Set.encard_le_encard hsub).trans ((hB E hS.le).trans ?_)
      exact_mod_cast Nat.le_add_left B SubfieldAlgebraicIndependent_2
    · exact (not_lt.mp hN).trans (by exact_mod_cast Nat.le_add_right SubfieldAlgebraicIndependent_2 B)
  calc (Prod.fst '' Q).encard ≤ (f '' (Prod.fst '' Q₀)).encard := Set.encard_le_encard hAddBound_19
    _ ≤ (Prod.fst '' Q₀).encard := Set.encard_image_le _ _
    _ ≤ _ := (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((commuteInProof_2 + (SubfieldAlgebraicIndependent_2 + B) : ℕ) : ℕ∞) := by
      push_cast
      exact add_le_add expInProof_151 (by exact_mod_cast finsuppSingle_53)

theorem encardLeB_2 (hF : NumberFieldFinrankCondition_20) (hL : ∀ d, toAffinePoint_2 {d} fun C L => L + C)
    (hK : ∀ d, CenterInvariant n {d} fun C L => L + C) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    ∃ B : ℕ, ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
      (P : Set (F × F)), finrank ℚ F = d → IsCurveFunctionField F K → functionFieldGenus F K = g → IsModel G₀ t y → DegreeLe G₀ (n g) →
      (∀ (G : F[X][X]) (t' y' : K), IsModel G t' y' → DegreeLe G (n g) → height G₀ ≤ height G + 1) →
      P.Finite → (∀ p ∈ P, G₀.evalEval p.1 p.2 = 0) → (Prod.fst '' P).encard ≤ B := by
  choose FInProof hBf using heightLeB hF hL hK hg
  refine ⟨∑ k ∈ Finset.range (d + 1), FInProof k,
    fun F K _ _ _ _ G₀ t y P finiteDimensionalInProof_43 hKc hGenusEqG hm hd hminImpl hP aevalElim_16 => ?_⟩
  set s : F × F → ℝ := fun p => ht p.1 + ht p.2
  have hs0 : ∀ p, 0 ≤ s p := fun p => add_nonneg (valueNonneg_2 _) (valueNonneg_2 _)
  set Z : Set F := {x | ∃ i j, (G₀.coeff i).coeff j = x ∧ x ≠ 0}
  set T : F × F → Set F := fun p => Z ∪ {x | ∃ q ∈ P, s q ≤ s p ∧ (x = q.1 ∨ x = q.2)}
  set Φ : F × F → IntermediateField ℚ F := fun p => adjoin ℚ (T p)
  have hmono : ∀ p q, s p ≤ s q → Φ p ≤ Φ q := fun p q hpq =>
    adjoin.mono _ _ _ (Set.union_subset_union_right _ fun _ ⟨r, hr, hrs, hx⟩ => ⟨r, hr, hrs.trans hpq, hx⟩)
  have hle : ∀ p, finrank ℚ (Φ p) ≤ d := fun p =>
    (finrank_le_of_le_right le_top).trans_eq (finrank_top'.trans finiteDimensionalInProof_43)
  have hcov : Prod.fst '' P ⊆ ⋃ k ∈ Finset.range (d + 1), Prod.fst '' {p ∈ P | finrank ℚ (Φ p) = k} := by
    rintro _ ⟨p, hp, rfl⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (hle p))) ⟨p, ⟨hp, rfl⟩, rfl⟩
  refine (Set.encard_le_encard hcov).trans ((encardLeCard_2 _ _).trans ?_)
  push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  set R := {p ∈ P | finrank ℚ (Φ p) = k}
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, Set.image_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨p₀, hp₀, hToFinsetExistsMinImage⟩ := Set.exists_min_image R s (hP.subset (Set.sep_subset _ _)) hR
  have hΦ : ∀ q ∈ R, Φ q = Φ p₀ := fun q hq => by
    rcases le_total (s q) (s p₀) with h' | h'
    · exact IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hq.2.trans hp₀.2.symm)
    · exact (IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hp₀.2.trans hq.2.symm)).symm
  have hT : ∀ x ∈ T p₀, ht x ≤ height G₀ + s p₀ := by
    rintro x (⟨i, j, rfl, hx⟩ | ⟨q, hq, hqs, rfl | rfl⟩)
    · linarith [coeffLeNatDegree G₀ hx, hs0 p₀]
    · linarith [valueNonneg_2 q.2, heightNonneg G₀]
    · linarith [valueNonneg_2 q.1, heightNonneg G₀]
  have hcoefImpl : ∀ i j, (G₀.coeff i).coeff j ∈ Φ p₀ := fun i j => by
    by_cases hx : (G₀.coeff i).coeff j = 0
    · rw [hx]; exact zero_mem _
    · exact subset_adjoin ℚ _ (Or.inl ⟨i, j, rfl, hx⟩)
  have hmem : ∀ q ∈ R, q.1 ∈ Φ p₀ ∧ q.2 ∈ Φ p₀ := fun q hq => by
    rw [← hΦ q hq]
    exact ⟨subset_adjoin ℚ _ (Or.inr ⟨q, hq.1, le_rfl, Or.inl rfl⟩),
      subset_adjoin ℚ _ (Or.inr ⟨q, hq.1, le_rfl, Or.inr rfl⟩)⟩
  exact hBf k F K G₀ t y (T p₀) (s p₀) R hKc hGenusEqG hm hd hminImpl hp₀.2 (hs0 p₀) hT hcoefImpl
    fun q hq => ⟨(hmem q hq).1, (hmem q hq).2, aevalElim_16 q hq.1, hToFinsetExistsMinImage q hq⟩

end CenterInvariantCondition

open CenterInvariantCondition in
theorem heightBoundEvalEval : CenterInvariantCondition := by
  intro hP hF n hM hL hK g hg d
  obtain ⟨B, hB⟩ := encardLeB_2 hF hL hK hg d
  obtain ⟨c, hc⟩ := hP (n g)
  refine ⟨c * (B + 1), fun F _ _ finiteDimensionalInProof_43 K _ _ hKc hGenusEqG => ?_⟩
  obtain ⟨G₀, t, y, hm, hd, hminImpl⟩ := heightBound_15 hM hKc hGenusEqG hg
  have aevalElim_16 : (Prod.fst '' {p : F × F | G₀.evalEval p.1 p.2 = 0}).encard ≤ B :=
    encardLeB_4 fun P errInProof_14 hPf => hB F K G₀ t y P finiteDimensionalInProof_43 hKc hGenusEqG hm hd hminImpl hPf fun p hp => errInProof_14 hp
  calc (pointsImpl F K).encard ≤ c * ((Prod.fst '' {p : F × F | G₀.evalEval p.1 p.2 = 0}).encard + 1) :=
        (hc F K G₀ t y hKc hm hd).1
    _ ≤ c * ((B : ℕ∞) + 1) := by gcongr
    _ = ((c * (B + 1) : ℕ) : ℕ∞) := by push_cast; rfl

end Corollaries.Curves
