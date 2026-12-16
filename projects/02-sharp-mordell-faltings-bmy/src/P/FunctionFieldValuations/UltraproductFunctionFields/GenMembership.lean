import P.FunctionFieldValuations.UltraproductFunctionFields.FunctionFieldCastInvNat

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

namespace CastInvNatKaehlerDifferentialTheory

theorem logGt_3 {L : Type} [Field L] {n n' k : ℕ} {A a : Fin n → L} {B b : Fin n' → L} {γ : L} {U : ValuationSubring L}
    (h0 : γ ≠ 0) (e : ∀ i j, A i * b j = γ ^ k * a i * B j) (ha : ∀ i, a i ∈ U) (hb : ∀ j, b j ∈ U) {i₀ j₀}
    (u : U.valuation (a i₀) = 1) (u' : U.valuation (b j₀) = 1) : FilterLogCondition U k A B γ := by
  have v : ∀ i j, U.valuation (A i) * U.valuation (b j) = U.valuation γ ^ k * U.valuation (B j) * U.valuation (a i) :=
    fun i j => by rw [← map_mul, e, map_mul, map_mul, map_pow, mul_right_comm]
  have w : U.valuation (A i₀) = U.valuation γ ^ k * U.valuation (B j₀) := by simpa [u, u'] using v i₀ j₀
  refine ⟨h0, i₀, j₀, fun i => ?_, fun j => ?_, w⟩
  · have := v i j₀
    rw [u', mul_one, ← w] at this
    rw [this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (ha i))
  · have := v i₀ j
    rw [u, mul_one, w, mul_assoc, mul_right_inj' (pow_ne_zero _ (by simpa using h0))] at this
    rw [← this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (hb j))

end CastInvNatKaehlerDifferentialTheory
open CastInvNatKaehlerDifferentialTheory

theorem genMembership_3 (_h : ValuationDataValuationData) : GeneralPositionImpl := by
  classical
  intro K L _ _ _ _ Φ d S
  obtain ⟨f₀, m₀, e₀, s₀, u₀⟩ := existsLocalRingValuationBound S
  obtain ⟨t, ht⟩ := ex m₀
  have co := (bGt Φ.toPointedFamily).2.1
  have ne := valueNeZero_92 co
  have : ∀ y, ∃ w, comapAlgebraMap S.q ⤳ y → w ≠ 0 ∧ Value S.q (e₀ * (Φ.valuationBound_8 y / Φ.valuationBound_8 (comapAlgebraMap S.q))⁻¹) w := fun y => by
    by_cases h : comapAlgebraMap S.q ⤳ y
    · have u := mulNeZeroMulMem u₀ (xDistinct (filterEventually co h))
      obtain ⟨w, hw⟩ := ex u.2.1
      exact ⟨w, fun _ => ⟨(evalIff_8 hw).2 u, hw⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose w hw using this
  refine ⟨fun y => d t / w y, fun y h => ?_⟩
  obtain ⟨u, ⟨fs, i₀, us⟩, fr, j₀, algebraMapInProof_10⟩ := Φ.presentation y
  choose a ha using fun i => ex (le h (fs i))
  choose b hb using fun j => ex (le h (fr j))
  have a0 := (evalIff_8 (ha i₀)).2 (isUnitIdentity h us)
  have b0Impl := (evalIff_8 (hb j₀)).2 (isUnitIdentity h algebraMapInProof_10)
  have key : ∀ f e f' e', Φ.SubgroupEquivBoxPminData (Φ.valuationBound_8 y) f e → Value S.q f f' → Value S.q e e' → ∀ i j,
      S.A i * (e' ^ Φ.k * b j) = d f' ^ Φ.k * a i * S.B j := fun f e f' e' s v v' i j => by
    refine S.cross u f (e * Φ.valuationBound_8 y) f' _ _ i j s v (ha i) ?_
    convert mul (pow v' Φ.k) (hb j) using 1
    ring
  have k₀ := key f₀ _ t _ (s₀.trans (by rw [inv_div, mul_assoc, div_mul_cancel₀ _ (ne y)])) ht (hw y h).2
  have finsuppStrictBound := (hw y h).1
  have k₁ : ∀ i j, S.A i * b j = (d t / w y) ^ Φ.k * a i * S.B j := fun i j => by
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, ← k₀, eq_div_iff (pow_ne_zero _ finsuppStrictBound)]
    ring
  have g0Impl : d t / w y ≠ 0 := fun z => S.hANeZero (funext fun i => by
    have := k₁ i j₀
    rw [z, zero_pow Φ.pos.ne', zero_mul, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right b0Impl)
  have t0 : d t ≠ 0 := fun z => g0Impl (by rw [z, zero_div])
  refine ⟨g0Impl, fun z h' => ?_, fun f e f' e' s v v' => ?_, insert (u * Φ.s i₀)⁻¹ (insert (u * Φ.valuationBound_8 y ^ Φ.k * Φ.r j₀)⁻¹
    (Finset.univ.image (fun i => u * Φ.s i) ∪ Finset.univ.image fun j => u * Φ.valuationBound_8 y ^ Φ.k * Φ.r j)),
    ?_, fun U m => ?_⟩
  · have := (hw z h').1
    have := u₀.1
    have := ne y
    have := ne z
    have := ne (comapAlgebraMap S.q)
    convert mul (hw z h').2 (fderivIdentity (hw y h).2 finsuppStrictBound) using 1 <;> field_simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 S.hMap_39
    refine mul_right_cancel₀ a0 (mul_right_cancel₀ hj ?_)
    rw [← key f e f' e' s v v', mul_left_comm, k₁, mul_pow]
    ring
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rintro _ (rfl | rfl | ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩)
    exacts [us.2.2, algebraMapInProof_10.2.2, fs i, fr j]
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at m
    have measureInProof_2 := fun i => coeffMemE (m _ (.inr (.inr (.inl ⟨i, Finset.mem_univ _, rfl⟩)))) (ha i)
    have submoduleInProof_8 := fun j => coeffMemE (m _ (.inr (.inr (.inr ⟨j, Finset.mem_univ _, rfl⟩)))) (hb j)
    exact logGt_3 g0Impl k₁ measureInProof_2 submoduleInProof_8 (valuationEqOne a0 (measureInProof_2 _) (coeffMemE (m _ (.inl rfl)) (fderivIdentity (ha _) a0)))
      (valuationEqOne b0Impl (submoduleInProof_8 _) (coeffMemE (m _ (.inr (.inl rfl))) (fderivIdentity (hb _) b0Impl)))

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
