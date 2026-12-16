import P.ArithmeticHyperbolicity.GeneralTypeModels.CountSizeCharZeroMap
import P.ArithmeticHyperbolicity.GeneralTypeModels.PowBoundFilterCondition

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Height
open Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory Arithmetic.BombieriLang.HwxValNegTheory

namespace Arithmetic.GeneralTypeModels

variable {L K F F' N : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] [Field F'] [Algebra F' L]
  [Field N] {X : Model L K}

theorem SubfieldMvPolynomialCondition_2.aMembership_55 {s : PointImpl K F} {y : Fin (X.M + 1) → F} (hc : SubfieldMvPolynomialCondition_2 X s.A s.φ y) {π : PointImpl F N}
    (hπ : BombieriLang.ArithmeticCondition_4 π) {a : K} (ha : a ∈ subfieldInProof_26 X F) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  have zero : ∀ c (h : c ∈ s.A), s.φ ⟨c, h⟩ = 0 → c ∈ (comp π s).A ∧ (comp π s).val c = 0 := fun c h h0 => by
    have hvImpl : s.val c = 0 := (pointEq s h).trans h0
    exact ⟨iffIff_2.2 ⟨h, hvImpl ▸ zero_mem _⟩, by rw [pointEqIffIffEq, hvImpl, valueEqZero_112]⟩
  rcases hc.1 a ha with h | ⟨h, h0⟩
  · rcases hc.1 a⁻¹ (inv_mem ha) with h' | ⟨h', h0⟩
    · exact aMembership_22 hπ h h'
    · exact Or.inl (by simpa using (zero _ h' h0).1)
  · exact Or.inr (zero _ h h0)

theorem AlgebraMapCountCondition.map [DecidableEq F'] {Δ : ModelCountSizeEqnData X} {T : Finset F} {y : Fin (X.M + 1) → F} (ψ : F →+* F')
    (hψ : ∀ a, algebraMap F' L (ψ a) = algebraMap F L a) (h : AlgebraMapCountCondition Δ T y) :
    AlgebraMapCountCondition Δ (T.image ψ) (ψ ∘ y) := by
  obtain ⟨hy, a, ha, h⟩ := h
  have e : algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y := funext fun i => hψ _
  refine ⟨e ▸ hy, fun j l => ψ (a j l), fun j l => by rw [e, hψ, ha], fun O hT j b hb hO => ?_⟩
  have hvImpl : ∀ l, ψ (a j l) / (ψ ∘ y) b ^ Δ.deg j = ψ (a j l / y b ^ Δ.deg j) := fun l => by simp
  simp only [hvImpl]
  rcases h (O.comap ψ) (fun c hc => hT _ (Finset.mem_image_of_mem _ hc)) j b (fun h0 => hb (by simp [h0]))
    (fun i => by simpa [ValuationSubring.mem_comap] using hO i) with ⟨l, hl⟩ | ⟨x, hx, hl⟩
  · exact Or.inl ⟨l, not_lt.1 fun h' => not_lt.2 hl ((comapIffValuation_15 ψ O _).2 h')⟩
  · refine Or.inr ⟨ψ x, (comapIffValuation_15 ψ O x).1 hx, fun l => ?_⟩
    have := (comapIffValuation_11 ψ O ((a j l / y b ^ Δ.deg j) ^ Δ.weight j) (x ^ Δ.level)).1
      (by rw [map_pow, map_pow]; exact hl l)
    rwa [map_pow ψ, map_pow ψ, map_pow, map_pow] at this

theorem algebraMapEqZero_2 [CharZero L] [CharZero F] (hF : (⊤ : IntermediateField ℚ F).FG) (A : Finset L) :
    ∃ (F' : IntermediateField ℚ L) (ψ : F →+* F'), (⊤ : IntermediateField ℚ F').FG ∧
      (∀ a, algebraMap F' L (ψ a) = algebraMap F L a) ∧ ∀ a ∈ A, a ∈ Set.range (algebraMap F' L) := by
  classical
  obtain ⟨s, hs⟩ := hF
  let F' := IntermediateField.adjoin ℚ ((A ∪ s.image (algebraMap F L) : Finset L) : Set L)
  have hmem : ∀ a, algebraMap F L a ∈ F' := fun a => by
    have hle : IntermediateField.adjoin ℚ (s : Set F) ≤ F'.comap (algebraMap F L).toRatAlgHom :=
      IntermediateField.adjoin_le_iff.2 fun c hc => IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))
    exact hle (hs ▸ trivial)
  exact ⟨F', (algebraMap F L).codRestrict F' hmem,
    (IntermediateField.fg_top_iff).2 (IntermediateField.essFiniteType_iff.2 ⟨_, rfl⟩), fun _ => rfl, fun a ha =>
      ⟨⟨a, IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 (Finset.mem_union_left _ ha))⟩, rfl⟩⟩

theorem smoothOpens_2 : ArithmeticCondition_343 := by
  classical
  intro smooth iSupConstZero_3 opensInProof L K _ _ _ _ X Δ p m E Y τ f hLogHeight hMaxEqBy hSLeUniv
  obtain ⟨r, t, subgroupInProof_4, G₀, -, hT₀, hrel⟩ := countSizeCharZeroMap iSupConstZero_3 L K X Δ p m E τ f (Finset.univ.image Y.x) hMaxEqBy hSLeUniv
  obtain ⟨G, g, hG, hDetIdentityDistinct, hbo⟩ := opensInProof L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X hLogHeight
  let DifferentiableOnBallCondition_2 : Finset K := subgroupInProof_4 ∪ G₀.image (fun a : E => (a : K)) ∪
    Finset.univ.image (fun symInProof : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn symInProof.1 symInProof.2))
  obtain ⟨A₁, hA₁⟩ := iSupConstZero_3 L K (Set.range X.x) DifferentiableOnBallCondition_2
  suffices H : ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      (∀ a ∈ A₀ ∪ A₁ ∪ Finset.univ.image t, a ∈ Set.range (algebraMap F L)) →
        ProjectivizationAevalCondition X Y G {y | AlgebraMapCountCondition Δ T y} by
    refine ⟨G, g, hG, hDetIdentityDistinct, fun F _ _ _ T hF => ?_⟩
    obtain ⟨F', ψ, hF', hψ, hA⟩ := algebraMapEqZero_2 hF (A₀ ∪ A₁ ∪ Finset.univ.image t)
    refine (H F' (T.image ψ) hF' hA).subset fun Q ⟨hQ, y, hy, e, q, c, hq⟩ =>
      ⟨hQ, ψ ∘ y, AlgebraMapCountCondition.map ψ hψ hy, e, q, c, fun i => ?_⟩
    rw [show algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y from funext fun i => hψ _]
    exact hq i
  intro F _ _ _ T hAevalEqDerivation hAF
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hdefImpl : ∀ a ∈ DifferentiableOnBallCondition_2, a ∈ subfieldInProof_26 X F := fun a ha => aMemSubfield_2
    ((hA₁ F (fun a ha => hAF a (by simp [ha])) a ha).1 (by rw [X.adjoin_x]; trivial))
  choose tFImpl htF using fun i => hAF (t i) (by simp)
  obtain ⟨r', t', ht'⟩ := existsIsTranscendenceBasis_4 hAevalEqDerivation
  obtain ⟨h, MatrixConditionCondition, listHeightLog, hA⟩ := BombieriLang.hleadAlgebraMap F (Fin r') t' (T ∪ Finset.univ.image tFImpl)
    (fun a _ => isAlgebraicGtCoord ht' a)
  choose addSubgroupInProof_2 hCr using hrel
  let B : ℕ → ℝ := fun d => max MatrixConditionCondition 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (addSubgroupInProof_2 d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ G₀} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := BombieriLang.natDegreeInProof_6 BombieriLang.towerInProof_10 BombieriLang.ofFiniteNum
    F ι r' t' C hAevalEqDerivation ht'
  have hAevalEqZero_6 : ∀ i, Y.x i ∈ G₀ := fun i => hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine (hfin.image fun σ => Submodule.span L {fun i => algebraMap F L (σ (Sum.inl ⟨Y.x i, hAevalEqZero_6 i⟩))}).of_injOn
    (f := Projectivization.submodule) ?_ Projectivization.submodule_injective.injOn
  rintro Q ⟨hMvPolynomialIdentity_14, y, hy, hmaps⟩
  obtain ⟨R, φ, hcen⟩ := hA₀ F (fun a ha => hAF a (by simp [ha])) y hy.1
  let s : PointImpl K F := ⟨R, φ⟩
  have hcen' : SubfieldMvPolynomialCondition_2 X s.A s.φ y := hcen
  obtain ⟨hAevalGtElim, hAlgebraMapHmaps, hStarIdentity_2⟩ := hbo F R φ y Q.rep hy.1 hcen hmaps hMvPolynomialIdentity_14
  have hSubfieldIdentity_26 : ∀ a ∈ G₀, (a : K) ∈ subfieldInProof_26 X F := fun a ha => hdefImpl _ (by simp [DifferentiableOnBallCondition_2, ha])
  have hLtMaxOfLtRight : ∀ a ∈ G₀, (a : K) ∈ s.A := fun a ha => hAlgebraMapHmaps a ha (hSubfieldIdentity_26 a ha)
  have htv : ∀ i, s.val (algebraMap L K (t i)) = tFImpl i := fun i => htF i ▸ (hcen'.algebraMapEqC (tFImpl i)).2
  let σ : ι → F := fun
    | Sum.inl a => s.val (a.1 : K)
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => tFImpl i
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro N _ _ π hπ logHeightInProof_29 hDivMulCancelIdentity_2 i
    have hL := logNonneg N
    set ℓ := Real.log |(discr N : ℝ)|
    set d := finrank ℚ N
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := hDivMulCancelIdentity_2 (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ MatrixConditionCondition * (d + H) → X ≤ B d * (1 + ℓ + H) := by
      intro X hX
      have h1 : MatrixConditionCondition * (d + H) ≤ max MatrixConditionCondition 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + ℓ + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right MatrixConditionCondition 0)
      calc X ≤ max MatrixConditionCondition 0 * (d + H) := hX.trans h1
        _ ≤ max MatrixConditionCondition 0 * ((d + 1) * (1 + ℓ + H)) := h3
        _ = B d * (1 + ℓ + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image tFImpl, a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + ℓ + H) := fun a ha logHeightInProof_25 =>
      hB _ (hA N π logHeightInProof_29 hinv a (Set.mem_insert_of_mem _ ha) logHeightInProof_25)
    have hBC : B d * (1 + ℓ + H) ≤ C d * (1 + ℓ + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have hInrIdentity_16 : ∀ c ∈ T, c ∈ π.A := fun c hc => hDivMulCancelIdentity_2 (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := hCr d N (comp π s) (T.image π.val) rfl
        (fun a ha => hcen'.aMembership_55 hπ (hdefImpl a (by simp [DifferentiableOnBallCondition_2, ha])))
        (fun a ha => iffIff_2.2 ⟨hLtMaxOfLtRight a ha, hDivMulCancelIdentity_2 (Sum.inl ⟨a, ha⟩)⟩)
        (algebraMapMapRatCastMem (k := F) hπ fun c => (hcen'.algebraMapEqC c).2)
        (fun w hw => powBoundFilterCondition L K X Δ F N s π y T w hcen' hy hπ
          (fun j l => hdefImpl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
          fun c hc => ⟨hInrIdentity_16 c hc, hw _ (Finset.mem_image_of_mem _ hc)⟩) a ha
      simp only [pointEqIffIffEq, htv] at key
      have hS1 : ∑ i, logHeight₁ (π.val (tFImpl i)) ≤ r * (B d * (1 + ℓ + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (tFImpl i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            (hDivMulCancelIdentity_2 (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + ℓ + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (hInrIdentity_16 c hc)
        simpa using this
      have hW : 1 + ℓ ≤ 1 + ℓ + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + ℓ + ∑ i, logHeight₁ (π.val (tFImpl i)) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + ℓ + H) := by nlinarith
      have hS : 0 ≤ 1 + ℓ + ∑ i, logHeight₁ (π.val (tFImpl i)) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val (a : K))) ≤ addSubgroupInProof_2 d * (1 + ℓ + ∑ i, logHeight₁ (π.val (tFImpl i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (addSubgroupInProof_2 d) 0 * (1 + ℓ + ∑ i, logHeight₁ (π.val (tFImpl i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (addSubgroupInProof_2 d) 0 * ((1 + (r + T.card) * B d) * (1 + ℓ + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (addSubgroupInProof_2 d) 0 * (1 + (r + T.card) * B d) * (1 + ℓ + H) := by ring
        _ ≤ C d * (1 + ℓ + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (hDivMulCancelIdentity_2 (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (hDivMulCancelIdentity_2 (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA N π logHeightInProof_29 hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · have hQ : Q.rep = Q.rep 0 • fun i => algebraMap F L (s.val (Y.x i : K)) := funext fun i => by
      obtain ⟨hm, hi⟩ := hStarIdentity_2 i (hSubfieldIdentity_26 _ (hAevalEqZero_6 i))
      rw [Pi.smul_apply, smul_eq_mul, pointEq s hm]
      exact hi
    rw [Q.submodule_eq, hQ, Submodule.span_singleton_smul_eq hAevalGtElim.isUnit]

end Arithmetic.GeneralTypeModels
