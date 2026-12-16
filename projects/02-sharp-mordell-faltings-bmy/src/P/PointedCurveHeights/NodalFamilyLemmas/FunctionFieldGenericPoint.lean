import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace functionFieldGenericPoint
open AlgebraicGeometry CategoryTheory

theorem xMembership_21 {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : AevalUniformBoundsCondition β) {M M' : ℕ+}
    (h : M ∣ M') {x : L} (hx : x ∈ β M) : x ∈ β M' := by
  obtain ⟨k, rfl⟩ := h
  exact hβ.mono M k hx

theorem sumMemAeval {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : AevalUniformBoundsCondition β) (K : ℕ+) :
    ∀ (n : ℕ) (x : Fin n → L), (∀ l, x l ∈ β K) → ∑ l, x l ∈ β ((2 * K) ^ n)
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero]
    rcases hβ.total 0 with h | h
    · exact h
    · simpa using h
  | n + 1, x, hx => by
    rw [Fin.sum_univ_succ, pow_succ']
    exact hβ.add K _ (x 0) (hx 0) _ (sumMemAeval hβ K n (fun l => x l.succ) fun l => hx l.succ)

theorem valueIdentity_4 {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (p : Spec (.of L) ⟶ X) {n : ℕ} (x y : Fin n → X.functionField) (inlEqPow zy : Fin n → L)
    (hx : ∀ l, Value p (x l) (inlEqPow l)) (hy : ∀ l, Value p (y l) (zy l)) :
    Value p (∑ l, x l * y l) (∑ l, inlEqPow l * zy l) := by
  choose a ha ha' using hx
  choose b hb hb' using hy
  refine ⟨∑ l, a l * b l, ?_, ?_⟩
  · simp [map_sum, map_mul, ha, hb]
  · simp [map_sum, map_mul, ha', hb']

end functionFieldGenericPoint

open AlgebraicGeometry CategoryTheory functionFieldGenericPoint

theorem functionFieldGenericPoint : ArithmeticConditionCondition_78 := by
  intro _ reflInProof_14 iffInProof_4 hBijectiveKerIdentity _ hOne hProductIdentity_2 Φ ι κ _ _ W V U S S' functionFieldInProof_21 functionFieldInProof_22 coeffReverse hPullEqCover
  have hdec : ∀ i j f, ∃ (n : ℕ) (a g' : Fin n → Φ.X.functionField),
      (f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i) →
      (∀ l, IsRegularOnImpl (U j) (a l) ∧ ∃ g : Γ(Φ.T, V i), TargetRepCondition Φ.π g (g' l)) ∧
        f = ∑ l, a l * g' l := by
    intro i j f
    by_cases h : f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i
    · obtain ⟨n, a, g', g, hg, hf⟩ := hProductIdentity_2 Φ.X Φ.T Φ.π Φ.b (U j) (V i) f (hPullEqCover i j).1
        (coeffReverse i).2.1 h.2 ((hPullEqCover i j).2.2 f h.1)
      exact ⟨n, a, g', fun _ => ⟨fun l => ⟨(hg l).1, g l, (hg l).2⟩, hf⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h' => absurd h' h⟩
  choose len coef pull hP using hdec
  let D : ι → κ → Set Φ.X.functionField := fun i j =>
    {f | f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i}
  have hD : ∀ i j, (D i j).Finite := fun i j => (hPullEqCover i j).2.1.subset fun _ hf => hf.1
  let A : κ → Set Φ.X.functionField := fun j => ⋃ i, ⋃ f ∈ D i j, Set.range (coef i j f)
  let G : ι → Set Φ.X.functionField := fun i => ⋃ j, ⋃ f ∈ D i j, Set.range (pull i j f)
  have hA : ∀ j, (A j).Finite ∧ ∀ a ∈ A j, IsRegularOnImpl (U j) a := by
    refine fun j => ⟨Set.finite_iUnion fun i => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [A, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨i, f, hf, l, rfl⟩ := ha
    exact ((hP i j f hf).1 l).1
  have hG : ∀ i, (G i).Finite ∧ ∀ g ∈ G i, IsRegularOnImpl (W i) g := by
    refine fun i => ⟨Set.finite_iUnion fun j => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [G, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, f, hf, l, rfl⟩ := ha
    obtain ⟨g, h, hh⟩ := ((hP i j f hf).1 l).2
    intro z hz
    rw [← hh]
    exact ((reflInProof_14 Φ.X).2.2 _ h _ z ((coeffReverse i).1 hz)).1
  obtain ⟨hBddAboveLen_2, hBddAboveLen⟩ : BddAbove (⋃ i, ⋃ j, len i j '' D i j) :=
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (hD i j).image _).bddAbove
  obtain ⟨submoduleMatrix, hN1⟩ := hOne Φ.X (Φ.π ≫ Φ.b) ι W (fun i => S i ∪ G i) functionFieldInProof_21 fun i =>
    ⟨(coeffReverse i).2.2.1.union (hG i).1, fun f hf => hf.elim ((coeffReverse i).2.2.2 f) ((hG i).2 f)⟩
  obtain ⟨N2, hN2⟩ := hOne Φ.X (Φ.π ≫ Φ.b) κ U A functionFieldInProof_22 hA
  refine ⟨submoduleMatrix * N2 * (2 * (submoduleMatrix * N2 * (submoduleMatrix * N2))) ^ hBddAboveLen_2, fun E _ p β hβ => ?_⟩
  obtain ⟨i, hpi, hpS⟩ := hN1 E p β hβ
  have hSubmoduleMatrixIdentity_15 : submoduleMatrix ∣ submoduleMatrix * N2 * (2 * (submoduleMatrix * N2 * (submoduleMatrix * N2))) ^ hBddAboveLen_2 :=
    (dvd_mul_right submoduleMatrix N2).trans (dvd_mul_right _ _)
  refine ⟨i, ⟨hpi, fun f hf => ?_⟩, fun L _ σ q β' hβ' hmaps hq => ?_⟩
  · obtain ⟨z, hz, hvImpl⟩ := hpS f (Or.inl hf)
    exact ⟨z, xMembership_21 hβ hSubmoduleMatrixIdentity_15 hz, hvImpl⟩
  obtain ⟨j, hqjImpl, hqA⟩ := hN2 L q β' hβ'
  have hpV : comapAlgebraMap p ∈ Φ.π ⁻¹ᵁ V i := (coeffReverse i).1 hpi
  have hqV : comapAlgebraMap q ∈ Φ.π ⁻¹ᵁ V i := by
    have e1 : comapAlgebraMap (q ≫ Φ.π) = comapAlgebraMap (spec σ ≫ p ≫ Φ.π) := by rw [hq]
    have e2 : comapAlgebraMap (q ≫ Φ.π) = Φ.π (comapAlgebraMap q) := rfl
    have e3Impl : comapAlgebraMap (spec σ ≫ p ≫ Φ.π) = Φ.π (comapAlgebraMap (spec σ ≫ p)) := rfl
    have e4 : comapAlgebraMap (spec σ ≫ p) = comapAlgebraMap p := ((iffInProof_4 Φ.X E p).2.2 L σ).1
    show Φ.π (comapAlgebraMap q) ∈ V i
    rw [← e2, e1, e3Impl, e4]
    exact hpV
  refine ⟨j, hqjImpl, fun f hf => ?_⟩
  have hfDImpl : f ∈ D i j := ⟨hf, ((genericPoint_spec Φ.X).mem_open_set_iff
    (U j ⊓ Φ.π ⁻¹ᵁ V i).isOpen).2 ⟨comapAlgebraMap q, trivial, hqjImpl, hqV⟩⟩
  obtain ⟨hreg, hfeq⟩ := hP i j f hfDImpl
  have ha : ∀ l, ∃ z ∈ β' N2, Value q (coef i j f l) z := fun l =>
    hqA _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨f, hfDImpl, Set.mem_range_self l⟩⟩)
  have hg : ∀ l, ∃ z ∈ β' submoduleMatrix, Value q (pull i j f l) z := by
    intro l
    obtain ⟨z, hz, hvImpl⟩ := hpS _ (Or.inr
      (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨f, hfDImpl, Set.mem_range_self l⟩⟩))
    obtain ⟨g, h, hh⟩ := (hreg l).2
    refine ⟨σ z, hmaps submoduleMatrix hz, ?_⟩
    rw [← hh] at hvImpl ⊢
    have s1 := ((iffInProof_4 Φ.X E p).2.1 _ h _ z hpV).1 hvImpl
    rw [Scheme.Hom.app_eq_appLE] at s1
    have s2 := (((hBijectiveKerIdentity Φ.X _ E).1 p).2.2 Φ.T Φ.π (V i) le_rfl g z hpV).1 s1
    have s3Impl := (((hBijectiveKerIdentity Φ.T (V i) E).1 (p ≫ Φ.π)).2.1 L σ g z s2)
    rw [← hq] at s3Impl
    have s4Impl := (((hBijectiveKerIdentity Φ.X _ L).1 q).2.2 Φ.T Φ.π (V i) le_rfl g (σ z) hqV).2 s3Impl
    rw [← Scheme.Hom.app_eq_appLE] at s4Impl
    exact ((iffInProof_4 Φ.X L q).2.1 _ h _ _ hqV).2 s4Impl
  choose matrixInProof_62 hza hva using ha
  choose twoNeZeroSub hMulIdentity_13 hValuationIdentity_4 using hg
  have hvImpl := valueIdentity_4 q _ _ _ _ hva hValuationIdentity_4
  rw [← hfeq] at hvImpl
  refine ⟨∑ l, matrixInProof_62 l * twoNeZeroSub l, ?_, hvImpl⟩
  have hlen : len i j f ≤ hBddAboveLen_2 :=
    hBddAboveLen (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ⟨f, hfDImpl, rfl⟩⟩⟩)
  refine xMembership_21 hβ' ((pow_dvd_pow _ hlen).trans (dvd_mul_left _ _))
    (sumMemAeval hβ' _ _ _ fun l => hβ'.mul _ _ _ ?_ _ ?_)
  · exact xMembership_21 hβ' (dvd_mul_left N2 submoduleMatrix) (hza l)
  · exact xMembership_21 hβ' (dvd_mul_right submoduleMatrix N2) (hMulIdentity_13 l)

end Arithmetic.SmoothCurve.NodalFamilyLemmas
