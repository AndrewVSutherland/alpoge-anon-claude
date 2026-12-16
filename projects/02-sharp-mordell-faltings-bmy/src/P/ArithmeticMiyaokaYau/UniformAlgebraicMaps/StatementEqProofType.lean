import P.ArithmeticMiyaokaYau.UniformAlgebraicMaps.RelativeInequalityAt

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open MvPolynomial FunctionFieldCurves Parshin SearchHeights PlainLogHeightNonnegTheory
open Parshin.SpecialisationHeights (avImpl)
open scoped Classical Pointwise NNReal

namespace FiniteIioMemMulTheory

theorem isAlgebraicInProof_119 {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (A : IntermediateField ℚ K) (h : ∀ c, algebraMap F K c ∈ A) : Algebra.IsAlgebraic A K := by
  let : Algebra F A := ((algebraMap F K).codRestrict A h).toAlgebra
  have : IsScalarTower F A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := F) A

theorem existsCharZeroIsAlgClosed_2 (x : ℕ → ℂ) : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (σ : K →+* ℂ)
    (y : ℕ → K), (∀ u, x u = σ (y u)) ∧ ∀ A : IntermediateField ℚ K, (∀ u, y u ∈ A) → Algebra.IsAlgebraic A K := by
  let F := Subfield.closure (Set.range x)
  have gen : ∀ (K : Type) [Field K] [CharZero K] [Algebra F K] [Algebra.IsAlgebraic F K] (A : IntermediateField ℚ K),
      (∀ u, algebraMap F K ⟨x u, Subfield.subset_closure ⟨u, rfl⟩⟩ ∈ A) → Algebra.IsAlgebraic A K := by
    intro K _ _ _ _ A h
    refine isAlgebraicInProof_119 (F := F) A fun ⟨c, hc⟩ => ?_
    have : F ≤ (A.toSubfield.comap (algebraMap F K)).map F.subtype := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨u, rfl⟩
      exact ⟨_, h u, rfl⟩
    obtain ⟨c', h1, rfl⟩ := this hc
    exact h1
  let σ : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨AlgebraicClosure F, _, inferInstance, inferInstance, σ, _, fun u => (σ.commutes ⟨x u, _⟩).symm,
    gen (AlgebraicClosure F)⟩

theorem univIdentity_28 {K ι : Type} [Fintype ι] (g : K → ℝ) (c : ι → K) :
    (⨆ a : (Finset.univ.image c : Finset K), g a) = ⨆ j, g (c j) := by
  unfold iSup
  congr 1
  ext t
  simp

theorem derivIdealSheafIterate_pow_le {K : Type} [Field K] (β : Valuation K ℝ≥0) {S : Finset K} {c : ℝ≥0} (h : ∀ s ∈ S, β s ≤ c) (a : ℕ) :
    ∀ t ∈ S ^ a, β t ≤ c ^ a := by
  induction a with
  | zero => intro t ht; rw [pow_zero, Finset.mem_one] at ht; simp [ht]
  | succ a ih =>
    intro t ht
    rw [pow_succ] at ht
    obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_mul.1 ht
    rw [map_mul, pow_succ]
    exact mul_le_mul' (ih s hs) (h s' hs')

theorem rangeInProof_103 {K : Type} [Field K] (r : ℕ) (y : ℕ → K) (i j : ℕ) : (Set.range (rangeEqTop r y i j)).Finite := by
  refine (((Set.finite_Iio (4 * r + 2)).image (rangeEqTop r y i j)).insert 0).subset ?_
  rintro _ ⟨u, rfl⟩
  by_cases hu : u < 4 * r + 2
  · exact Or.inr ⟨u, hu, rfl⟩
  · left
    unfold rangeEqTop
    split_ifs
    · rw [aevalEqRange, ite_eq_right (by omega), zero_div]
    · rw [valueEqZero_382 y (by omega), zero_div]

theorem statement_eq_proof_type {K k k' : Type} [Field K] [Field k] [Field k'] (σ : K →+* k) (ι : K →+* k') (y : ℕ → K) :
    ReadCondition (fun u => σ (y u)) fun u => ι (y u) := by
  intro p
  have h1 : aeval (fun u => σ (y u)) p = σ (aeval y p) := (comp_aeval_apply y σ.toIntAlgHom p).symm
  have h2 : aeval (fun u => ι (y u)) p = ι (aeval y p) := (comp_aeval_apply y ι.toIntAlgHom p).symm
  rw [h1, h2, map_eq_zero σ, map_eq_zero ι]

end FiniteIioMemMulTheory

open FiniteIioMemMulTheory in
theorem orIffNotImpRightNotNot : IntegralDataCondition := by
  intro midInProof_2 hInt hC r m x ⟨⟨i₀, hi₀, hs₀⟩, l₀, hl₀, ht₀⟩
  refine or_iff_not_imp_right.2 fun hallImpl => ?_
  rw [not_not] at hallImpl
  obtain ⟨K, _, _, _, σ, y, hy, halg⟩ := existsCharZeroIsAlgClosed_2 (aevalEqRange r x)
  have hx : ∀ u < 2 * r, x u = σ (y u) := fun u hu => by rw [← hy, aevalEqRange, ite_eq_left hu]
  let S : Finset K := Finset.univ.image fun i : Fin r => y (2 * i)
  let T : Finset K := Finset.univ.image fun i : Fin r => y (2 * i + 1)
  let H : Finset K := Finset.univ.image fun j : Fin (2 * r + 1) => logGtRec 1 y j
  have addMembership : ∀ l < r, y (2 * l + 1) ∈ T := fun l hl => Finset.mem_image.2 ⟨⟨l, hl⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨f, n, hf, hD⟩ := midInProof_2 K S T H m (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩)
    ⟨y (2 * i₀), Finset.mem_image.2 ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, rfl⟩, fun h => hs₀ (by
      rw [hx _ (by omega), h, map_zero])⟩
    ⟨y (2 * l₀ + 1), addMembership _ hl₀, fun h => ht₀ (by rw [hx _ (by omega), h, map_zero])⟩
    (halg _ fun u => by
      by_cases hu : u < 2 * r
      · exact IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨u + 1, by omega⟩, Finset.mem_univ _, rfl⟩))
      · have : y u = 0 := by rw [← map_eq_zero σ, ← hy, aevalEqRange, ite_eq_right hu]
        rw [this]
        exact zero_mem _)
    (fun L Ω _ _ _ t ht ι => by
      have := hallImpl L Ω t ht (fun u => ι (y u)) (by rw [funext hy]; exact statement_eq_proof_type σ ι y)
      have e (c : Fin r → K) : (fun b : FieldPointAbsoluteValueStrictData L t => Real.log (SpecialisationHeights.IsCompactContDiffCondition.submoduleEqTop ⟨Ω, ι, avImpl b.1⟩ (Finset.univ.image c))) =
          fun b : FieldPointAbsoluteValueStrictData L t => Real.log (⨆ i, (b.1 (ι (c i)) : ℝ)) :=
        funext fun b => congrArg Real.log (univIdentity_28 (fun a => (b.1 (ι a) : ℝ)) c)
      rw [e, e]
      exact this)
  have key : ∀ p : Fin r × Fin (2 * r + 1) × Fin r, ∃ N, y (2 * p.1) * logGtRec 1 y p.2.1 = 0 ∨
      MonicCondition N (f * y (2 * p.2.2 + 1) ^ (m * n + 1) / (y (2 * p.1) ^ (m * n) * logGtRec 1 y p.2.1 ^ n))
        (rangeEqTop r y p.1 p.2.1) := by
    rintro ⟨i, j, l⟩
    dsimp only
    by_cases h0 : y (2 * i) * logGtRec 1 y j = 0
    · exact ⟨0, .inl h0⟩
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
    have := hInt K (rangeInProof_103 r y i j).toFinset
      (f * y (2 * l + 1) ^ (m * n + 1) / (y (2 * i) ^ (m * n) * logGtRec 1 y j ^ n)) fun β hβ hz => by
        have hz' (u) : β (rangeEqTop r y i j u) ≤ 1 := hz _ ((Set.Finite.mem_toFinset _).2 ⟨u, rfl⟩)
        have p1 : 0 < β (y (2 * i)) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff β).2 h1)
        have p2 : 0 < β (logGtRec 1 y j) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff β).2 h2)
        have hS : ∀ s ∈ S, β s ≤ β (y (2 * i)) := fun s hs => by
          obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hs
          have := hz' (2 * i')
          rwa [rangeEqTop, ite_eq_left (by omega), aevalEqRange, ite_eq_left (by omega), map_div₀, div_le_one₀ p1] at this
        have hH : ∀ s ∈ H, β s ≤ β (logGtRec 1 y j) := fun s hs => by
          obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hs
          have := hz' (2 * j' + 1)
          rwa [rangeEqTop, ite_eq_right (by omega), show (2 * j' + 1) / 2 = (j' : ℕ) by omega, succIteEqLeftEq y (by omega), map_div₀,
            div_le_one₀ p2] at this
        obtain ⟨t, ht, le⟩ := hD β hβ _
          (Finset.mul_mem_mul (Finset.mem_singleton_self f) (Finset.pow_mem_pow (addMembership l l.2)))
        obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_mul.1 ht
        rw [map_div₀, map_mul β (_ ^ _), map_pow β (y (2 * i)), map_pow β (logGtRec 1 y j), div_le_one₀ (by positivity)]
        rw [map_mul β s] at le
        exact le.trans (mul_le_mul' (derivIdealSheafIterate_pow_le β hS _ s hs) (derivIdealSheafIterate_pow_le β hH _ s' hs'))
    rw [Set.Finite.coe_toFinset] at this
    obtain ⟨N, hN⟩ := (hC.ex _ _).1 this
    exact ⟨N, .inr hN⟩
  choose N hN using key
  refine ⟨n, Finset.univ.sup N, linearIndependentIff_3.2 ⟨σ f, (map_ne_zero σ).2 hf, (relativeInequalityAtIff_2 σ hC hx).2 fun i hi j hj l hl => ?_⟩⟩
  exact (hN (⟨i, hi⟩, ⟨j, by omega⟩, ⟨l, hl⟩)).imp_right (hC.mono (Finset.le_sup (Finset.mem_univ _)))

end Arithmetic.EffectiveFormImpl
